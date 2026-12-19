/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Coactions on direct limits of comodule algebras

Let `A i` be `k`-algebras and let `H i` be bialgebras over `k`. Both
families are indexed by a directed order `ι`, with transition maps `α i j` and `β i j`. Let each
`ρ i : A i → A i ⊗[k] H i` be a right coaction, and let these coactions be compatible with the
transition maps. Then the direct limit of the `A i` carries a coaction that restricts to
each `ρ i`. This file constructs that coaction. It also proves that it is coassociative and that
it satisfies the counit law, with respect to the comultiplication and the counit of the direct
limit of the `H i`.

## Main definitions

* `TauCeti.DirectLimit.coaction`: the coaction on the direct limit of the algebras.
* `TauCeti.DirectLimit.comul`: the comultiplication on the direct limit of the bialgebras.
* `TauCeti.DirectLimit.counit`: the counit on the direct limit of the bialgebras.

## Main results

* `TauCeti.DirectLimit.coaction_comp`: the coaction restricts to `ρ i` on each `A i`.
* `TauCeti.DirectLimit.coaction_coassoc`: the coaction is coassociative.
* `TauCeti.DirectLimit.coaction_counit`: the coaction satisfies the counit law.

## References

-/

public section

open scoped TensorProduct

namespace TauCeti.DirectLimit

variable {k : Type*} [CommSemiring k]
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable {A H : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra k (A i)]
variable [∀ i, Semiring (H i)] [∀ i, Bialgebra k (H i)]
variable (α : ∀ i j, i ≤ j → A i →ₐ[k] A j) (β : ∀ i j, i ≤ j → H i →ₐ[k] H j)
variable [DirectedSystem A fun i j h => α i j h] [DirectedSystem H fun i j h => β i j h]
variable (ρ : ∀ i, A i →ₐ[k] A i ⊗[k] H i)

/-- The coaction on the direct limit of the algebras `A i`, induced by the coactions `ρ i`.
It needs the compatibility `hρ` of the coactions with the transition maps. -/
noncomputable def coaction (hρ : ∀ i j (h : i ≤ j),
    (ρ j).comp (α i j h) = (Algebra.TensorProduct.map (α i j h) (β i j h)).comp (ρ i)) :
    DirectLimit A (fun i j h => α i j h) →ₐ[k]
      DirectLimit A (fun i j h => α i j h) ⊗[k] DirectLimit H (fun i j h => β i j h) :=
  DirectLimit.Algebra.lift A (fun i j h => α i j h) _
    (fun i => (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
      (DirectLimit.Algebra.of H (fun i j h => β i j h) i)).comp (ρ i))
    fun i j h x => by
      have hA : (DirectLimit.Algebra.of A (fun i j h => α i j h) j).comp (α i j h) =
          DirectLimit.Algebra.of A (fun i j h => α i j h) i :=
        AlgHom.ext fun a => DirectLimit.Algebra.of_f (G := A) (f := fun i j h => α i j h) h a
      have hB : (DirectLimit.Algebra.of H (fun i j h => β i j h) j).comp (β i j h) =
          DirectLimit.Algebra.of H (fun i j h => β i j h) i :=
        AlgHom.ext fun a => DirectLimit.Algebra.of_f (G := H) (f := fun i j h => β i j h) h a
      have key : (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) j)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) j)).comp
            (Algebra.TensorProduct.map (α i j h) (β i j h)) =
          Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
            (DirectLimit.Algebra.of H (fun i j h => β i j h) i) := by
        rw [← Algebra.TensorProduct.map_comp, hA, hB]
      have e : (ρ j) (α i j h x) = Algebra.TensorProduct.map (α i j h) (β i j h) (ρ i x) :=
        DFunLike.congr_fun (hρ i j h) x
      have e' : Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) j)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) j)
          (Algebra.TensorProduct.map (α i j h) (β i j h) (ρ i x)) =
          Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
            (DirectLimit.Algebra.of H (fun i j h => β i j h) i) (ρ i x) :=
        DFunLike.congr_fun key (ρ i x)
      -- `change` unfolds `DirectLimit.Algebra.lift` on the generator; `rw` cannot do that.
      change Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) j)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) j) (ρ j (α i j h x)) =
          Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
            (DirectLimit.Algebra.of H (fun i j h => β i j h) i) (ρ i x)
      rw [e, e']

/-- The comultiplication on the direct limit of the bialgebras `H i`, induced by the
comultiplications of the `H i`. It needs the compatibility `hΔ` with the transition maps. -/
noncomputable def comul (hΔ : ∀ i j (h : i ≤ j),
    (Algebra.TensorProduct.map (β i j h) (β i j h)).comp (Bialgebra.comulAlgHom k (H i)) =
      (Bialgebra.comulAlgHom k (H j)).comp (β i j h)) :
    DirectLimit H (fun i j h => β i j h) →ₐ[k]
      DirectLimit H (fun i j h => β i j h) ⊗[k] DirectLimit H (fun i j h => β i j h) :=
  DirectLimit.Algebra.lift H (fun i j h => β i j h) _
    (fun i => (Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
      (DirectLimit.Algebra.of H (fun i j h => β i j h) i)).comp (Bialgebra.comulAlgHom k (H i)))
    fun i j h x => by
      have hB : (DirectLimit.Algebra.of H (fun i j h => β i j h) j).comp (β i j h) =
          DirectLimit.Algebra.of H (fun i j h => β i j h) i :=
        AlgHom.ext fun a => DirectLimit.Algebra.of_f (G := H) (f := fun i j h => β i j h) h a
      have key : (Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) j)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) j)).comp
            (Algebra.TensorProduct.map (β i j h) (β i j h)) =
          Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
            (DirectLimit.Algebra.of H (fun i j h => β i j h) i) := by
        rw [← Algebra.TensorProduct.map_comp, hB]
      have e : Algebra.TensorProduct.map (β i j h) (β i j h) (Bialgebra.comulAlgHom k (H i) x) =
          Bialgebra.comulAlgHom k (H j) (β i j h x) :=
        DFunLike.congr_fun (hΔ i j h) x
      have e' : Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) j)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) j)
          (Algebra.TensorProduct.map (β i j h) (β i j h) (Bialgebra.comulAlgHom k (H i) x)) =
          Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
            (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
            (Bialgebra.comulAlgHom k (H i) x) :=
        DFunLike.congr_fun key (Bialgebra.comulAlgHom k (H i) x)
      -- `change` unfolds `DirectLimit.Algebra.lift` on the generator; `rw` cannot do that.
      change Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) j)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) j)
          (Bialgebra.comulAlgHom k (H j) (β i j h x)) =
          Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
            (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
            (Bialgebra.comulAlgHom k (H i) x)
      rw [← e, e']

/-- The counit on the direct limit of the bialgebras `H i`, induced by the counits of the `H i`.
It needs the compatibility `hε` with the transition maps. -/
noncomputable def counit (hε : ∀ i j (h : i ≤ j),
    (Bialgebra.counitAlgHom k (H j)).comp (β i j h) = Bialgebra.counitAlgHom k (H i)) :
    DirectLimit H (fun i j h => β i j h) →ₐ[k] k :=
  DirectLimit.Algebra.lift H (fun i j h => β i j h) _
    (fun i => Bialgebra.counitAlgHom k (H i))
    fun i j h x => DFunLike.congr_fun (hε i j h) x

/-- The coaction on the canonical image of `x : A i` is the image of `ρ i x`. -/
theorem coaction_apply_of
    (hρ : ∀ i j (h : i ≤ j),
      (ρ j).comp (α i j h) = (Algebra.TensorProduct.map (α i j h) (β i j h)).comp (ρ i))
    (i : ι) (x : A i) :
    coaction α β ρ hρ (DirectLimit.Algebra.of A (fun i j h => α i j h) i x) =
      Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i) (ρ i x) :=
  (rfl)

/-- The comultiplication on the canonical image of `x : H i` is the image of `Δ x`. -/
theorem comul_apply_of
    (hΔ : ∀ i j (h : i ≤ j),
      (Algebra.TensorProduct.map (β i j h) (β i j h)).comp (Bialgebra.comulAlgHom k (H i)) =
        (Bialgebra.comulAlgHom k (H j)).comp (β i j h))
    (i : ι) (x : H i) :
    comul β hΔ (DirectLimit.Algebra.of H (fun i j h => β i j h) i x) =
      Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i) (Bialgebra.comulAlgHom k (H i) x) :=
  (rfl)

/-- The counit on the canonical image of `x : H i` is the counit of `x`. -/
theorem counit_apply_of
    (hε : ∀ i j (h : i ≤ j),
      (Bialgebra.counitAlgHom k (H j)).comp (β i j h) = Bialgebra.counitAlgHom k (H i))
    (i : ι) (x : H i) :
    counit β hε (DirectLimit.Algebra.of H (fun i j h => β i j h) i x) =
      Bialgebra.counitAlgHom k (H i) x :=
  (rfl)

/-- The coaction restricts to `ρ i` on the canonical image of each algebra `A i`. -/
theorem coaction_comp
    (hρ : ∀ i j (h : i ≤ j),
      (ρ j).comp (α i j h) = (Algebra.TensorProduct.map (α i j h) (β i j h)).comp (ρ i))
    (i : ι) :
    (coaction α β ρ hρ).comp (DirectLimit.Algebra.of A (fun i j h => α i j h) i) =
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i)).comp (ρ i) :=
  -- holds by the definition of `coaction` (`DirectLimit.Algebra.lift` on generators)
  (rfl)

/-- The coaction on the direct limit of the algebras is coassociative. -/
theorem coaction_coassoc
    (hρ : ∀ i j (h : i ≤ j),
      (ρ j).comp (α i j h) = (Algebra.TensorProduct.map (α i j h) (β i j h)).comp (ρ i))
    (hΔ : ∀ i j (h : i ≤ j),
      (Algebra.TensorProduct.map (β i j h) (β i j h)).comp (Bialgebra.comulAlgHom k (H i)) =
        (Bialgebra.comulAlgHom k (H j)).comp (β i j h))
    (hρco : ∀ i,
      (Algebra.TensorProduct.assoc k k k (A i) (H i) (H i)).toAlgHom.comp
        ((Algebra.TensorProduct.map (ρ i) (AlgHom.id k (H i))).comp (ρ i)) =
      (Algebra.TensorProduct.map (AlgHom.id k (A i)) (Bialgebra.comulAlgHom k (H i))).comp (ρ i)) :
    (Algebra.TensorProduct.assoc k k k (DirectLimit A (fun i j h => α i j h))
      (DirectLimit H (fun i j h => β i j h)) (DirectLimit H (fun i j h => β i j h))).toAlgHom.comp
      ((Algebra.TensorProduct.map (coaction α β ρ hρ)
        (AlgHom.id k (DirectLimit H (fun i j h => β i j h)))).comp (coaction α β ρ hρ)) =
    (Algebra.TensorProduct.map (AlgHom.id k (DirectLimit A (fun i j h => α i j h)))
      (comul β hΔ)).comp (coaction α β ρ hρ) := by
  apply DirectLimit.Algebra.hom_ext; intro i
  have hL : (Algebra.TensorProduct.map (coaction α β ρ hρ)
      (AlgHom.id k (DirectLimit H (fun i j h => β i j h)))).comp
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i)) =
      (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) i))
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i)).comp
      (Algebra.TensorProduct.map (ρ i) (AlgHom.id k (H i))) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      coaction_comp α β ρ hρ i, AlgHom.id_comp, AlgHom.comp_id]
  have hCo : (comul β hΔ).comp (DirectLimit.Algebra.of H (fun i j h => β i j h) i) =
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i)).comp
        (Bialgebra.comulAlgHom k (H i)) :=
    (rfl) -- holds by the definition of `comul` (`DirectLimit.Algebra.lift` on generators)
  have hR : (Algebra.TensorProduct.map (AlgHom.id k (DirectLimit A (fun i j h => α i j h)))
      (comul β hΔ)).comp
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i)) =
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) i))).comp
      (Algebra.TensorProduct.map (AlgHom.id k (A i)) (Bialgebra.comulAlgHom k (H i))) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, hCo,
      AlgHom.id_comp, AlgHom.comp_id]
  have hN : (Algebra.TensorProduct.assoc k k k (DirectLimit A (fun i j h => α i j h))
      (DirectLimit H (fun i j h => β i j h)) (DirectLimit H (fun i j h => β i j h))).toAlgHom.comp
      (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) i))
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i)) =
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (Algebra.TensorProduct.map (DirectLimit.Algebra.of H (fun i j h => β i j h) i)
          (DirectLimit.Algebra.of H (fun i j h => β i j h) i))).comp
      (Algebra.TensorProduct.assoc k k k (A i) (H i) (H i)).toAlgHom := by
    refine Algebra.TensorProduct.ext' fun y z => ?_
    induction y using TensorProduct.inductionOn with
    | tmul a g => rfl
    | add y₁ y₂ h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
  refine AlgHom.ext fun x => ?_
  have c := DFunLike.congr_fun (coaction_comp α β ρ hρ i) x
  have e1 := DFunLike.congr_fun hL (ρ i x)
  have e2 := DFunLike.congr_fun hN (Algebra.TensorProduct.map (ρ i) (AlgHom.id k (H i)) (ρ i x))
  have e3 := DFunLike.congr_fun hR (ρ i x)
  have e4 := DFunLike.congr_fun (hρco i) x
  simp only [AlgHom.comp_apply] at c e1 e2 e3 e4 ⊢
  rw [c, e1, e2, e4, e3]

/-- The coaction on the direct limit of the algebras satisfies the counit law. -/
theorem coaction_counit
    (hρ : ∀ i j (h : i ≤ j),
      (ρ j).comp (α i j h) = (Algebra.TensorProduct.map (α i j h) (β i j h)).comp (ρ i))
    (hε : ∀ i j (h : i ≤ j),
      (Bialgebra.counitAlgHom k (H j)).comp (β i j h) = Bialgebra.counitAlgHom k (H i))
    (hρcu : ∀ i,
      (Algebra.TensorProduct.map (AlgHom.id k (A i)) (Bialgebra.counitAlgHom k (H i))).comp
        (ρ i) = (Algebra.TensorProduct.rid k k (A i)).symm.toAlgHom) :
    (Algebra.TensorProduct.map (AlgHom.id k (DirectLimit A (fun i j h => α i j h)))
      (counit β hε)).comp (coaction α β ρ hρ) =
    (Algebra.TensorProduct.rid k k (DirectLimit A (fun i j h => α i j h))).symm.toAlgHom := by
  apply DirectLimit.Algebra.hom_ext
  intro i
  have hcounit : (counit β hε).comp (DirectLimit.Algebra.of H (fun i j h => β i j h) i) =
      Bialgebra.counitAlgHom k (H i) :=
    -- holds by the definition of `counit` (`DirectLimit.Algebra.lift` on generators)
    (rfl)
  have hC' : (Algebra.TensorProduct.map (AlgHom.id k (DirectLimit A (fun i j h => α i j h)))
      (counit β hε)).comp
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (DirectLimit.Algebra.of H (fun i j h => β i j h) i)) =
      Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (Bialgebra.counitAlgHom k (H i)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hcounit]
  have hD' : Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
      (Bialgebra.counitAlgHom k (H i)) =
      (Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (AlgHom.id k k)).comp
      (Algebra.TensorProduct.map (AlgHom.id k (A i)) (Bialgebra.counitAlgHom k (H i))) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]
  have hrid : ∀ x : A i,
      Algebra.TensorProduct.map (DirectLimit.Algebra.of A (fun i j h => α i j h) i)
        (AlgHom.id k k) ((Algebra.TensorProduct.rid k k (A i)).symm x) =
      (Algebra.TensorProduct.rid k k (DirectLimit A (fun i j h => α i j h))).symm
        (DirectLimit.Algebra.of A (fun i j h => α i j h) i x) := fun x => by
    simp [Algebra.TensorProduct.rid_symm_apply]
  apply AlgHom.ext
  intro x
  have c := DFunLike.congr_fun (coaction_comp α β ρ hρ i) x
  have hC := DFunLike.congr_fun hC' (ρ i x)
  have hD := DFunLike.congr_fun hD' (ρ i x)
  have e3 := DFunLike.congr_fun (hρcu i) x
  simp only [AlgHom.comp_apply] at c hC hD e3 ⊢
  rw [c, hC, hD, e3]
  exact hrid x

end TauCeti.DirectLimit
