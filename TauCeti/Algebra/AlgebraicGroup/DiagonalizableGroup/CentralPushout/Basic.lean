/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ComoduleAlgebra
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Enlarging a central diagonalizable subgroup

Let `G = Spec H` be a flat affine group over a commutative ring `R`, let `D(X) → G` be a central
homomorphism from a diagonalizable group, with coordinate map `ε : H → R[X]`, and let
`p : Y → X` be a surjective homomorphism of commutative groups, so that `D(X)` is a closed subgroup
of `D(Y)`. This file constructs the affine group
```text
(G × D(Y)) / D(X),
```
where `D(X)` is embedded by `t ↦ (t, t⁻¹)`. The homomorphisms out of it are the homomorphisms out of
`G × D(Y)` that are trivial on `D(X)`. We call it the *central* pushout of `G` and `D(Y)` along
`D(X)`. It is not the pushout in the category of affine groups, since the images of `G` and `D(Y)`
in it commute. For example, if `D(X) = μ₂` and `D(Y) = 𝔾ₘ`, it is the group `(G × 𝔾ₘ) / μ₂` attached
to a central homomorphism `μ₂ → G`; for the centre of `G = SL₂` this is `GL₂`.

The coordinate ring is the ring of functions on `G × D(Y)` that are invariant under `D(X)`. It is
spanned by the functions `h ⊗ y`, where `y ∈ Y` and `h` is a function on `G` of weight `p y` for
`D(X)`. This description holds over every base ring, and is the main tool of the file.

## Main definitions

* `TauCeti.DiagonalizableGroup.antidiagonal`: the coordinate map of `D(X) → G × D(Y)`,
  `t ↦ (t, t⁻¹)`.
* `TauCeti.DiagonalizableGroup.centralPushout`: the coordinate Hopf algebra of the quotient
  `(G × D(Y)) / D(X)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.ι`: the coordinate map of the projection from
  `G × D(Y)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.lift`: the coordinate map of the homomorphism out of
  the quotient given by a homomorphism out of `G × D(Y)` that is trivial on `D(X)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.ofWeight`: the function `h ⊗ y` on the quotient, for
  `h` of weight `p y`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.mem_range_ι_iff`: the functions on the quotient are
  the functions on `G × D(Y)` of weight `1` for `D(X)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.exists_ι_comp_eq_iff`: the universal property of the
  quotient.
* `TauCeti.DiagonalizableGroup.CentralPushout.iSup_range_ofWeight`: the functions on the
  quotient are spanned by the functions `h ⊗ y`.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3, for the quotient `(G × 𝔾ₘ) / μ₂`.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIII, §5, for quotients by
  diagonalizable groups.
-/

public section

open CategoryTheory TensorProduct WithConv
open TauCeti.Bialgebra.TensorProduct

namespace TauCeti.DiagonalizableGroup

universe u v w x

section Antidiagonal

variable {R H Y X : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommGroup X] [Monoid Y]

/-- The coordinate map of the homomorphism `D(X) → G × D(Y)`, `t ↦ (t, t⁻¹)`, for a homomorphism
`D(X) → G` with coordinate map `ε` and the homomorphism `D(X) → D(Y)` given by `p : Y → X`. -/
noncomputable def antidiagonal (ε : H →ₐc[R] MonoidAlgebra R X) (p : Y →* X) :
    H ⊗[R] MonoidAlgebra R Y →ₐc[R] MonoidAlgebra R X :=
  (Bialgebra.mulBialgHom R (MonoidAlgebra R X)).comp
    (Bialgebra.TensorProduct.map ε (MonoidAlgebra.mapDomainBialgHom R p⁻¹))

variable (ε : H →ₐc[R] MonoidAlgebra R X) (p : Y →* X)

@[simp]
theorem antidiagonal_tmul (h : H) (a : MonoidAlgebra R Y) :
    antidiagonal ε p (h ⊗ₜ a) = ε h * MonoidAlgebra.mapDomainBialgHom R p⁻¹ a := by
  simp [antidiagonal]

@[simp]
theorem antidiagonal_comp_includeLeft : (antidiagonal ε p).comp includeLeft = ε :=
  mulBialgHom_comp_map_comp_includeLeft ..

@[simp]
theorem antidiagonal_comp_includeRight :
    (antidiagonal ε p).comp includeRight = MonoidAlgebra.mapDomainBialgHom R p⁻¹ :=
  mulBialgHom_comp_map_comp_includeRight ..

variable {ε p}

/-- The homomorphisms `D(X) → G × D(Y)` are natural in the group `G` under `D(X)`. -/
theorem antidiagonal_comp_map {H' : Type*} [Semiring H'] [Bialgebra R H']
    {ε' : H' →ₐc[R] MonoidAlgebra R X} {f : H →ₐc[R] H'} (hf : ε'.comp f = ε) :
    (antidiagonal ε' p).comp (Bialgebra.TensorProduct.map f (.id R (MonoidAlgebra R Y))) =
      antidiagonal ε p := by
  subst hf
  exact BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext' fun h a ↦ by simp

/-- The homomorphisms `D(X) → G × D(Y)` are natural in the group `D(X)`: the composite with the
homomorphism `D(X') → D(X)` given by `q : X → X'` is the homomorphism for `D(X') → G` and
`D(X') → D(Y)`. -/
theorem mapDomainBialgHom_comp_antidiagonal {X' : Type*} [CommGroup X'] (q : X →* X') :
    (MonoidAlgebra.mapDomainBialgHom R q).comp (antidiagonal ε p) =
      antidiagonal ((MonoidAlgebra.mapDomainBialgHom R q).comp ε) (q.comp p) :=
  BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext' fun h a ↦ by
    simp [← MonoidHom.comp_inv, MonoidAlgebra.mapDomainBialgHom_comp]

/-- If `D(X) → D(Y)` is a closed immersion, then so is `D(X) → G × D(Y)`. -/
theorem antidiagonal_surjective (hp : Function.Surjective p) :
    Function.Surjective (antidiagonal ε p) := by
  have h : Function.Surjective (MonoidAlgebra.mapDomainBialgHom R p⁻¹) :=
    MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R fun x ↦
      (hp x⁻¹).imp fun y hy ↦ by simp [hy]
  exact fun a ↦ (h a).imp' (includeRight (H₁ := H)) fun b hb ↦ by simp [hb]

/-- If `h` has weight `x` for `D(X) → G`, then `h ⊗ y` has weight `x * (p y)⁻¹` for
`D(X) → G × D(Y)`. -/
theorem tmul_single_mem_weightSpace_antidiagonal {x : X} {h : H}
    (hh : h ∈ weightSpace H ε.toCoalgHom x) (y : Y) :
    h ⊗ₜ[R] MonoidAlgebra.single y 1 ∈
      weightSpace (H ⊗[R] MonoidAlgebra R Y) (antidiagonal ε p).toCoalgHom (x * (p y)⁻¹) := by
  have hl : h ⊗ₜ[R] 1 ∈
      weightSpace (H ⊗[R] MonoidAlgebra R Y) (antidiagonal ε p).toCoalgHom x := by
    rw [← includeLeft_apply]
    refine coalgHom_apply_mem_weightSpace (C := H ⊗[R] MonoidAlgebra R Y) (D := H)
      (π' := ε.toCoalgHom) (π := (antidiagonal ε p).toCoalgHom) includeLeft.toCoalgHom ?_ hh
    rw [← BialgHom.comp_toCoalgHom, antidiagonal_comp_includeLeft]
  have hr : 1 ⊗ₜ[R] MonoidAlgebra.single y 1 ∈
      weightSpace (H ⊗[R] MonoidAlgebra R Y) (antidiagonal ε p).toCoalgHom (p y)⁻¹ := by
    rw [← includeRight_apply]
    refine coalgHom_apply_mem_weightSpace (C := H ⊗[R] MonoidAlgebra R Y) (D := MonoidAlgebra R Y)
      (π := (antidiagonal ε p).toCoalgHom) includeRight.toCoalgHom ?_
      (single_mem_weightSpace p⁻¹ y 1)
    rw [← BialgHom.comp_toCoalgHom, antidiagonal_comp_includeRight]
  simpa using mul_mem_weightSpace hl hr

/-- If `D(X) → G` is central, then so is `D(X) → G × D(Y)`. -/
theorem isCentralPoint_antidiagonal {R H Y X : Type*} [CommRing R] [Ring H] [Bialgebra R H]
    [CommGroup X] [Monoid Y] {ε : H →ₐc[R] MonoidAlgebra R X} {p : Y →* X}
    (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv (antidiagonal ε p).toAlgHom) := by
  rw [HopfAlgebra.isCentralPoint_tensorProduct_iff]
  refine ⟨?_, HopfAlgebra.isCentralPoint_of_isCocomm _⟩
  rw [BialgHom.mapDomain_apply]
  convert hε
  exact AlgHom.ext fun h ↦ by simp

end Antidiagonal

variable {R : Type u} {H : Type v} {Y : Type w} {X : Type x} [CommRing R] [CommRing H]
  [HopfAlgebra R H] [CommGroup X] [CommGroup Y] {ε : H →ₐc[R] MonoidAlgebra R X} {p : Y →* X}

/-- The Hopf ideal of the closed subgroup `D(X)` of `G × D(Y)`. -/
private noncomputable abbrev antidiagonalHopfIdeal (ε : H →ₐc[R] MonoidAlgebra R X)
    (hp : Function.Surjective p) : HopfIdeal R (H ⊗[R] MonoidAlgebra R Y) :=
  .kerOfSurjective (antidiagonal ε p) (antidiagonal_surjective hp)

private theorem isNormal_antidiagonalHopfIdeal
    (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p) :
    (antidiagonalHopfIdeal ε hp).IsNormal :=
  HopfIdeal.IsCentral.isNormal (H := .of R (H ⊗[R] MonoidAlgebra R Y)) <|
    (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral _ _).mp <|
      (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint _).mpr <|
        isCentralPoint_antidiagonal hε

variable [Module.Flat R H]

/-- The coordinate Hopf algebra of the affine group `(G × D(Y)) / D(X)`, for a central homomorphism
`D(X) → G` with coordinate map `ε` and a closed immersion `D(X) → D(Y)` given by a surjective
homomorphism `p : Y → X`. Here `D(X)` is embedded in `G × D(Y)` by `t ↦ (t, t⁻¹)`. -/
noncomputable def centralPushout (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
    (hp : Function.Surjective p) : CommHopfAlgCat.{max u v w} R :=
  CommHopfAlgCat.coinvariants (H := .of R (H ⊗[R] MonoidAlgebra R Y))
    (isNormal_antidiagonalHopfIdeal hε hp)

namespace CentralPushout

variable (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)

/-- The coordinate map of the projection `G × D(Y) → (G × D(Y)) / D(X)`. -/
noncomputable def ι : centralPushout hε hp →ₐc[R] H ⊗[R] MonoidAlgebra R Y :=
  (CommHopfAlgCat.coinvariantsι (H := .of R (H ⊗[R] MonoidAlgebra R Y))
    (isNormal_antidiagonalHopfIdeal hε hp)).hom

-- `ι` is by definition the inclusion of the subalgebra of invariant functions. This is unfolded in
-- the next two lemmas and in the flatness instance, and nowhere else.
theorem ι_injective : Function.Injective (ι hε hp) :=
  CommHopfAlgCat.hopfSubalgebraι_injective
    (isNormal_antidiagonalHopfIdeal hε hp).isHopfSubalgebra_coinvariants

/-- The functions on `(G × D(Y)) / D(X)` are the functions on `G × D(Y)` of weight `1` for
`D(X)`. -/
theorem mem_range_ι_iff {z : H ⊗[R] MonoidAlgebra R Y} :
    z ∈ (ι hε hp : centralPushout hε hp →ₐ[R] H ⊗[R] MonoidAlgebra R Y).range ↔
      z ∈ weightSpace (H ⊗[R] MonoidAlgebra R Y) (antidiagonal ε p).toCoalgHom 1 := by
  rw [← HopfIdeal.toSubmodule_coinvariants_kerOfSurjective _ (antidiagonal_surjective hp),
    Subalgebra.mem_toSubmodule]
  exact SetLike.ext_iff.mp (CommHopfAlgCat.range_hopfSubalgebraι
    (isNormal_antidiagonalHopfIdeal hε hp).isHopfSubalgebra_coinvariants) z

/-- The quotient `(G × D(Y)) / D(X)` is flat. -/
instance : Module.Flat R (centralPushout hε hp) :=
  -- The underlying module of `centralPushout` is by definition that of the invariant functions.
  inferInstanceAs (Module.Flat R (antidiagonalHopfIdeal ε hp).coinvariants)

/-! ### The universal property -/

/-- The projection `G × D(Y) → (G × D(Y)) / D(X)` is trivial on `D(X)`. -/
@[simp]
theorem antidiagonal_comp_ι : (antidiagonal ε p).comp (ι hε hp) =
    (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
      (Bialgebra.counitBialgHom R (centralPushout hε hp)) := by
  ext1 q
  have hq := map_eq_counit_smul_single_of_mem_weightSpace (antidiagonal ε p).toCoalgHom
    ((mem_range_ι_iff hε hp).mp ⟨q, rfl⟩)
  simpa [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def] using hq

variable {B : Type*} [Semiring B] [Bialgebra R B]

/-- The coordinate map of the homomorphism `(G × D(Y)) / D(X) → K` given by a homomorphism
`G × D(Y) → K` that is trivial on `D(X)`, with coordinate map `f`. -/
noncomputable def lift (f : B →ₐc[R] H ⊗[R] MonoidAlgebra R Y)
    (hf : (antidiagonal ε p).comp f =
      (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B)) :
    B →ₐc[R] centralPushout hε hp :=
  f.codRestrictOfInjective (ι hε hp) (ι_injective hε hp) fun b ↦ (mem_range_ι_iff hε hp).mpr <|
    coalgHom_apply_mem_weightSpace f.toCoalgHom (by rw [← BialgHom.comp_toCoalgHom, hf]) <| by
      classical
      rw [weightSpace_unitBialgHom_comp_counitBialgHom, ite_eq_left rfl]
      exact Submodule.mem_top

@[simp]
theorem ι_lift (f : B →ₐc[R] H ⊗[R] MonoidAlgebra R Y)
    (hf : (antidiagonal ε p).comp f =
      (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B)) (b : B) :
    ι hε hp (lift hε hp f hf b) = f b :=
  BialgHom.codRestrictOfInjective_comp_apply ..

@[simp]
theorem ι_comp_lift (f : B →ₐc[R] H ⊗[R] MonoidAlgebra R Y)
    (hf : (antidiagonal ε p).comp f =
      (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B)) :
    (ι hε hp).comp (lift hε hp f hf) = f :=
  BialgHom.codRestrictOfInjective_comp ..

/-- The homomorphism out of `(G × D(Y)) / D(X)` given by a homomorphism out of `G × D(Y)` is
unique. -/
theorem eq_lift {f : B →ₐc[R] H ⊗[R] MonoidAlgebra R Y}
    (hf : (antidiagonal ε p).comp f =
      (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B))
    {g : B →ₐc[R] centralPushout hε hp} (hg : (ι hε hp).comp g = f) : g = lift hε hp f hf :=
  BialgHom.eq_codRestrictOfInjective _ _ hg

/-- **The universal property of `(G × D(Y)) / D(X)`**: a homomorphism out of `G × D(Y)` factors
through the quotient exactly when it is trivial on `D(X)`. -/
theorem exists_ι_comp_eq_iff {f : B →ₐc[R] H ⊗[R] MonoidAlgebra R Y} :
    (∃ g, (ι hε hp).comp g = f) ↔ (antidiagonal ε p).comp f =
      (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B) := by
  refine ⟨?_, fun hf ↦ ⟨lift hε hp f hf, ι_comp_lift ..⟩⟩
  rintro ⟨g, rfl⟩
  rw [← BialgHom.comp_assoc, antidiagonal_comp_ι, BialgHom.unitBialgHom_comp_counitBialgHom_comp]

/-! ### The functions `h ⊗ y` -/

/-- The function `h ⊗ y` on `(G × D(Y)) / D(X)`, for `y ∈ Y` and a function `h` on `G` of weight
`p y` for `D(X)`. -/
noncomputable def ofWeight (y : Y) :
    weightSpace H ε.toCoalgHom (p y) →ₗ[R] centralPushout hε hp :=
  (((TensorProduct.mk R H (MonoidAlgebra R Y)).flip (MonoidAlgebra.single y 1)).comp
    (Submodule.subtype _)).codRestrictOfInjective (ι hε hp : _ →ₗ[R] _) (ι_injective hε hp)
      fun h ↦ (mem_range_ι_iff hε hp).mpr <| by
        simpa using tmul_single_mem_weightSpace_antidiagonal (p := p) h.property y

@[simp]
theorem ι_ofWeight (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    ι hε hp (ofWeight hε hp y h) = (h : H) ⊗ₜ MonoidAlgebra.single y 1 :=
  LinearMap.codRestrictOfInjective_comp_apply ..

@[simp]
theorem ofWeight_one (h1 : 1 ∈ weightSpace H ε.toCoalgHom (p 1)) : ofWeight hε hp 1 ⟨1, h1⟩ = 1 :=
  ι_injective hε hp <| by simp [MonoidAlgebra.one_def, Algebra.TensorProduct.one_def]

/-- The value of the function `h ⊗ y` at the identity is the value of `h` at the identity. -/
@[simp]
theorem counit_ofWeight (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    Coalgebra.counit (R := R) (ofWeight hε hp y h) = Coalgebra.counit (R := R) (h : H) := by
  rw [← CoalgHomClass.counit_comp_apply (ι hε hp), ι_ofWeight]
  simp

/-- The product of `h ⊗ y` and `h' ⊗ y'` is `h * h' ⊗ y * y'`. -/
@[simp]
theorem ofWeight_mul_ofWeight (y y' : Y) (h : weightSpace H ε.toCoalgHom (p y))
    (h' : weightSpace H ε.toCoalgHom (p y')) :
    ofWeight hε hp y h * ofWeight hε hp y' h' =
      ofWeight hε hp (y * y')
        ⟨h * h', by simpa using mul_mem_weightSpace h.property h'.property⟩ :=
  ι_injective hε hp <| by simp

/-- **The functions on `(G × D(Y)) / D(X)` are spanned by the functions `h ⊗ y`**, where `h` has
weight `p y` for `D(X)`. -/
theorem iSup_range_ofWeight : ⨆ y, LinearMap.range (ofWeight hε hp y) = ⊤ := by
  classical
  set S := ⨆ y, LinearMap.range (ofWeight hε hp y)
  -- The projection onto the functions of weight `1` for `D(X)` maps every tensor into the span.
  let P : H ⊗[R] MonoidAlgebra R Y →ₗ[R] H ⊗[R] MonoidAlgebra R Y :=
    Comodule.convolutionAction
      ((antidiagonal ε p).toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R X 1)))
  have hP (z : H ⊗[R] MonoidAlgebra R Y) : P z ∈ S.map (ι hε hp : _ →ₗ[R] _) := by
    have hy (y : Y) (h : H) : P (h ⊗ₜ MonoidAlgebra.single y 1) ∈ S.map (ι hε hp : _ →ₗ[R] _) := by
      refine DirectSum.IsInternal.induction (isInternal_weightSpace H ε.toCoalgHom)
        (motive := fun h ↦ P (h ⊗ₜ MonoidAlgebra.single y 1) ∈ S.map (ι hε hp : _ →ₗ[R] _))
        (fun x h hh ↦ ?_) (by simp) (fun h h' hh hh' ↦ ?_) h
      · have hw := tmul_single_mem_weightSpace_antidiagonal (p := p) hh y
        by_cases hx : p y = x
        · subst hx
          rw [mul_inv_cancel] at hw
          refine ⟨ofWeight hε hp y ⟨h, hh⟩, Submodule.mem_iSup_of_mem y ⟨_, rfl⟩, ?_⟩
          exact (ι_ofWeight ..).trans (convolutionAction_convPrecomp_monoidCoeff_of_mem hw).symm
        · have h0 : P (h ⊗ₜ MonoidAlgebra.single y 1) = 0 :=
            convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne
              (fun h1 ↦ hx (mul_inv_eq_one.mp h1.symm).symm) hw
          exact h0 ▸ zero_mem _
      · rw [TensorProduct.add_tmul, map_add]
        exact add_mem hh hh'
    induction z with
    | add z z' hz hz' => rw [map_add]; exact add_mem hz hz'
    | tmul h a =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [TensorProduct.tmul_add, map_add]; exact add_mem ha hb
      | single y r =>
        rw [← mul_one r, ← MonoidAlgebra.smul_single', ← TensorProduct.smul_tmul]
        exact hy y _
  refine Submodule.eq_top_iff'.mpr fun q ↦ ?_
  obtain ⟨s, hs, hsq⟩ := hP (ι hε hp q)
  have hq : P (ι hε hp q) = ι hε hp q :=
    convolutionAction_convPrecomp_monoidCoeff_of_mem ((mem_range_ι_iff hε hp).mp ⟨q, rfl⟩)
  exact ι_injective hε hp (hsq.trans hq) ▸ hs

/-- Two linear maps out of the functions on `(G × D(Y)) / D(X)` are equal if they agree on the
functions `h ⊗ y`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : centralPushout hε hp →ₗ[R] M}
    (hfg : ∀ y h, f (ofWeight hε hp y h) = g (ofWeight hε hp y h)) : f = g :=
  Submodule.hom_ext_of_iSup_eq_top (iSup_range_ofWeight hε hp) fun y _ ⟨h, hh⟩ ↦ hh ▸ hfg y h

end CentralPushout

end TauCeti.DiagonalizableGroup
