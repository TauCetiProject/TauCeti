/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Projective.Saturation

/-!
# Coalgebras with enough split finite projective subcoalgebras

Let `B` be a coalgebra over a commutative ring `R`. We say that `B` *has split finite
subcoalgebras* if every finitely generated submodule of `B` lies in a subcoalgebra `D` whose
underlying module is finite, projective and a direct summand of `B`. Then a comodule over `B` which
is finite over `R` is a comodule over one such `D`.

Over a principal ideal domain every coalgebra which is free as a module has this property. A
finitely generated submodule lies in a finite subcoalgebra `D₀`, and the saturation `D` of `D₀` is
a finitely generated direct summand of `B`. It is a subcoalgebra: if `p` is a projection of `B`
onto `D` and `a • c ∈ D₀` with `a ≠ 0`, then `p ⊗ p` fixes `a • Δ c`, hence fixes `Δ c`, because
`B ⊗ B` is torsion-free.

The property passes to tensor products and to arbitrary extensions of scalars. So it holds for
`S ⊗[R] B` over any commutative algebra `S` over a principal ideal domain `R`, if `B` is free over
`R`; here `S ⊗[R] B` need not be free over a principal ideal domain, and `S` can have torsion.

## Main declarations

* `TauCeti.HasSplitFiniteSubcoalgebras`: the property.
* `TauCeti.HasSplitFiniteSubcoalgebras.of_free`: free coalgebras over a principal ideal domain.
* `TauCeti.HasSplitFiniteSubcoalgebras.tensorProduct`, with the more precise
  `TauCeti.HasSplitFiniteSubcoalgebras.exists_split_tensorProduct_of_fg`: tensor products.
* `TauCeti.HasSplitFiniteSubcoalgebras.baseChange`: extension of scalars.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, for the finiteness theorem over a field.
* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*, Publications
  Mathématiques de l'IHÉS 34 (1968), §1, for coalgebras over a principal ideal domain.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

/-- A coalgebra `B` over `R` has split finite subcoalgebras if every finitely generated submodule of
`B` lies in the image of a coalgebra map `i : D → B` which has a linear retraction, where `D` is
finite and projective over `R`. The map `i` identifies `D` with a subcoalgebra of `B` which is a
direct summand as a module. -/
class HasSplitFiniteSubcoalgebras (R : Type u) (B : Type v) [CommRing R] [AddCommGroup B]
    [Module R B] [Coalgebra R B] : Prop where
  /-- Every finitely generated submodule lies in a split finite projective subcoalgebra. -/
  exists_split_of_fg (N : Submodule R B) (hN : N.FG) :
    ∃ (D : Type v) (_ : AddCommGroup D) (_ : Module R D) (_ : Coalgebra R D)
      (i : D →ₗc[R] B) (r : B →ₗ[R] D), Module.Finite R D ∧ Module.Projective R D ∧
        Function.LeftInverse r i ∧ (N : Set B) ⊆ Set.range i

/-- A finite projective coalgebra has split finite subcoalgebras: take the whole coalgebra. -/
instance (priority := low) HasSplitFiniteSubcoalgebras.of_finite_of_projective (R : Type u)
    (B : Type v) [CommRing R] [AddCommGroup B] [Module R B] [Coalgebra R B]
    [Module.Finite R B] [Module.Projective R B] :
    HasSplitFiniteSubcoalgebras R B where
  exists_split_of_fg _ _ := ⟨B, _, _, _, .id R B, .id, inferInstance, inferInstance, fun _ ↦ rfl,
    fun x _ ↦ ⟨x, rfl⟩⟩

section Saturation

variable (R : Type u) (B : Type v) [CommRing R] [AddCommGroup B] [Module R B] [Coalgebra R B]

variable {R B} in
/-- The saturation of a finite subcoalgebra, in a projective coalgebra over a Dedekind domain, is
closed under comultiplication. -/
private theorem comul_mem_range_of_mem_saturation [IsDedekindDomain R] [Module.Projective R B]
    {D : Subcoalgebra R B} (hD : D.toSubmodule.FG)
    ⦃c : B⦄ (hc : c ∈ Submodule.saturation (nonZeroDivisors R) D.toSubmodule) :
    Coalgebra.comul (R := R) c ∈ LinearMap.range
      (TensorProduct.map (Submodule.saturation (nonZeroDivisors R) D.toSubmodule).subtype
        (Submodule.saturation (nonZeroDivisors R) D.toSubmodule).subtype) := by
  obtain ⟨r, hr⟩ := hD.exists_leftInverse_subtype_saturation
  obtain ⟨a, ha, hac⟩ := Submodule.mem_saturation_iff.mp hc
  let p : B →ₗ[R] B := (Submodule.saturation (nonZeroDivisors R) D.toSubmodule).subtype ∘ₗ r
  have hp : p ∘ₗ D.carrier.subtype = D.carrier.subtype := LinearMap.ext fun x ↦
    congrArg Subtype.val (LinearMap.congr_fun hr ⟨x, Submodule.mem_saturation_of_mem x.property⟩)
  -- `p ⊗ p` fixes `a • Δ c = Δ (a • c)`, hence it fixes `Δ c`, as `B ⊗ B` is torsion-free.
  have hfix : TensorProduct.map p p (Coalgebra.comul (R := R) c) =
      Coalgebra.comul c := by
    obtain ⟨t, ht⟩ := D.comul_mem (Subcoalgebra.mem_toSubmodule.mp hac)
    refine smul_right_injective _ (nonZeroDivisors.ne_zero ha) ?_
    simp only [← map_smul]
    rw [← ht, TensorProduct.map_map, hp]
  rw [← hfix, TensorProduct.map_comp]
  exact ⟨_, rfl⟩

/-- A coalgebra over a principal ideal domain which is free as a module has split finite
subcoalgebras. -/
instance (priority := low) HasSplitFiniteSubcoalgebras.of_free [IsDomain R]
    [IsPrincipalIdealRing R] [Module.Free R B] :
    HasSplitFiniteSubcoalgebras R B where
  exists_split_of_fg N hN := by
    have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
    obtain ⟨D, hD, hND⟩ := Subcoalgebra.exists_finite_subcoalgebra_of_finite_submodule N
    have hD' : D.toSubmodule.FG := Module.Finite.iff_fg.mp hD
    obtain ⟨r, hr⟩ := hD'.exists_leftInverse_subtype_saturation
    let T : Subcoalgebra R B := .ofSubmodule _ (comul_mem_range_of_mem_saturation hD')
    have : Module.Finite R T.toSubmodule := Module.Finite.iff_fg.mpr hD'.saturation_nonZeroDivisors
    let := T.coalgebra
    exact ⟨T.toSubmodule, inferInstance, inferInstance, T.coalgebra, T.subtypeCoalgHom, r,
      inferInstance, inferInstance,
      fun x ↦ (congrArg r (T.subtypeCoalgHom_apply x)).trans (LinearMap.congr_fun hr x),
      fun x hx ↦ ⟨⟨x, Submodule.mem_saturation_of_mem (hND hx)⟩, T.subtypeCoalgHom_apply _⟩⟩

end Saturation

section TensorProduct

/-- The tensor product of retractions is a retraction of the tensor product of coalgebra maps. -/
theorem _root_.Coalgebra.TensorProduct.leftInverse_map {R A B D E : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Coalgebra R A] [AddCommGroup B] [Module R B] [Coalgebra R B]
    [AddCommGroup D] [Module R D]
    [Coalgebra R D] [AddCommGroup E] [Module R E] [Coalgebra R E] {i : D →ₗc[R] A} {r : A →ₗ[R] D}
    {j : E →ₗc[R] B} {s : B →ₗ[R] E} (hr : Function.LeftInverse r i)
    (hs : Function.LeftInverse s j) :
    Function.LeftInverse (TensorProduct.map r s) (Coalgebra.TensorProduct.map i j) := by
  intro x
  induction x with
  | tmul d e => simp [hr d, hs e]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (R : Type u) (A : Type w) (B : Type v) [CommRing R]
  [AddCommGroup A] [Module R A] [Coalgebra R A] [HasSplitFiniteSubcoalgebras R A]
  [AddCommGroup B] [Module R B] [Coalgebra R B] [HasSplitFiniteSubcoalgebras R B]

variable {R A B} in
/-- If `A` and `B` have split finite projective subcoalgebras, then every finitely generated
submodule of `A ⊗[R] B` lies in the image of `D ⊗[R] E` for two such subcoalgebras `D` of `A` and
`E` of `B`. -/
theorem HasSplitFiniteSubcoalgebras.exists_split_tensorProduct_of_fg {N : Submodule R (A ⊗[R] B)}
    (hN : N.FG) :
    ∃ (D : Type w) (_ : AddCommGroup D) (_ : Module R D) (_ : Coalgebra R D)
      (i : D →ₗc[R] A) (r : A →ₗ[R] D)
      (E : Type v) (_ : AddCommGroup E) (_ : Module R E) (_ : Coalgebra R E)
      (j : E →ₗc[R] B) (s : B →ₗ[R] E),
      Module.Finite R D ∧ Module.Projective R D ∧ Module.Finite R E ∧ Module.Projective R E ∧
      Function.LeftInverse r i ∧ Function.LeftInverse s j ∧
      (N : Set (A ⊗[R] B)) ⊆ Set.range (Coalgebra.TensorProduct.map i j) := by
  obtain ⟨t, rfl⟩ := hN
  obtain ⟨M₁, M₂, h₁, h₂, ht⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite _ t.finite_toSet
  obtain ⟨D, _, _, _, i, r, hD, hD', hr, hi⟩ :=
    HasSplitFiniteSubcoalgebras.exists_split_of_fg M₁ (Module.Finite.iff_fg.mp h₁)
  obtain ⟨E, _, _, _, j, s, hE, hE', hs, hj⟩ :=
    HasSplitFiniteSubcoalgebras.exists_split_of_fg M₂ (Module.Finite.iff_fg.mp h₂)
  refine ⟨D, _, _, _, i, r, E, _, _, _, j, s, hD, hD', hE, hE', hr, hs, ?_⟩
  suffices Submodule.span R (t : Set (A ⊗[R] B)) ≤
      LinearMap.range (TensorProduct.map i.toLinearMap j.toLinearMap) from this
  exact Submodule.span_le.mpr <| ht.trans <| TensorProduct.range_map_mono
    (by rwa [Submodule.range_subtype]) (by rwa [Submodule.range_subtype])

/-- The tensor product of two coalgebras with split finite subcoalgebras has split finite
subcoalgebras. -/
instance HasSplitFiniteSubcoalgebras.tensorProduct :
    HasSplitFiniteSubcoalgebras R (A ⊗[R] B) where
  exists_split_of_fg N hN := by
    obtain ⟨D, _, _, _, i, r, E, _, _, _, j, s, _, _, _, _, hr, hs, h⟩ :=
      HasSplitFiniteSubcoalgebras.exists_split_tensorProduct_of_fg hN
    exact ⟨D ⊗[R] E, _, _, _, Coalgebra.TensorProduct.map i j, TensorProduct.map r s,
      inferInstance, inferInstance, Coalgebra.TensorProduct.leftInverse_map hr hs, h⟩

end TensorProduct

section BaseChange

variable (R : Type u) (S : Type w) (B : Type v) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup B] [Module R B] [Coalgebra R B] [HasSplitFiniteSubcoalgebras R B]

/-- An extension of scalars of a coalgebra with split finite subcoalgebras has split finite
subcoalgebras. -/
instance HasSplitFiniteSubcoalgebras.baseChange :
    HasSplitFiniteSubcoalgebras S (S ⊗[R] B) where
  exists_split_of_fg N hN := by
    obtain ⟨t, rfl⟩ := hN
    obtain ⟨M, hM, ht⟩ :=
      TensorProduct.exists_finite_submodule_right_of_setFinite (t : Set (S ⊗[R] B)) t.finite_toSet
    obtain ⟨D, _, _, _, i, r, _, _, hr, hi⟩ :=
      HasSplitFiniteSubcoalgebras.exists_split_of_fg M (Module.Finite.iff_fg.mp hM)
    refine ⟨S ⊗[R] D, _, _, _, Coalgebra.TensorProduct.map (.id S S) i, r.baseChange S,
      inferInstance, inferInstance, ?_, ?_⟩
    · intro x
      induction x with
      | tmul s d => simp [hr d]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · suffices Submodule.span S (t : Set (S ⊗[R] B)) ≤
          LinearMap.range (i.toLinearMap.baseChange S) from this
      have hle : LinearMap.range (M.subtype.lTensor S) ≤
          LinearMap.range (i.toLinearMap.lTensor S) :=
        TensorProduct.range_map_mono le_rfl (by rwa [Submodule.range_subtype])
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      obtain ⟨y, hy⟩ := hle (ht hx)
      exact ⟨y, hy⟩

end BaseChange

end TauCeti
