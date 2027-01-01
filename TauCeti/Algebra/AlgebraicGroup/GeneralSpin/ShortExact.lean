/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Dickson
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Scalar
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Smooth
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.Algebra.Polynomial.Laurent.Smooth
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LocalRing
import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm

/-!
# The exact sequence `1 → 𝔾_m → GSpin(q) → SO(q) → 1` and the smoothness of `GSpin(q)`

Let `q` be a nondegenerate quadratic form on `R^n`, over any commutative ring `R` and with no
assumption on `2`, and let `b` be a basis of its Clifford algebra. The vector action
`ρ : GSpin(q) ⟶ SO(q)` is smooth and surjective, and its kernel is the group of scalars `𝔾_m`, so
that

```text
1 → 𝔾_m → GSpin(q) → SO(q) → 1
```

is a short exact sequence of affine groups over `R`. Since `𝔾_m` and `SO(q)` are smooth over `R`,
so is `GSpin(q)`, in every rank.

The group scheme `SO(q)` is described differently according to the parity of the rank. In odd rank
it is `ker(det) ⊆ O(q)` (`TauCeti.QuadraticOrthogonal.detKernelGroupScheme`), and the vector action
is `TauCeti.GeneralSpin.detKernelVectorAction`. In rank `2n ≥ 2` it is the kernel of the Dickson
invariant (`TauCeti.QuadraticOrthogonal.dicksonKernelGroupScheme`), and the vector action is
`TauCeti.GeneralSpin.dicksonKernelVectorAction`; nondegeneracy is then used in the equivalent form
`QuadraticForm.IsFlatLocallySplit`. In rank at most one `GSpin(q)` is `𝔾_m`.

## Main declarations

* `TauCeti.GeneralSpin.exists_toConv_comp_vectorActionMap_eq_iff`: a point of `O(q)` lifts to
  `GSpin(q)` exactly when it is conjugation by an element of the special Clifford group.
* `TauCeti.GeneralSpin.exists_comp_detKernelVectorActionMap_eq` and
  `TauCeti.GeneralSpin.exists_comp_dicksonKernelVectorActionMap_eq`: `GSpin(q)(A) → SO(q)(A)` is
  surjective for every local `R`-algebra `A` which splits `q`.
* `TauCeti.GeneralSpin.isShortExact_detKernelVectorActionMap_scalarMap` and
  `TauCeti.GeneralSpin.isShortExact_dicksonKernelVectorActionMap_scalarMap`: the short exact
  sequence, in odd and in positive even rank.
* `TauCeti.GeneralSpin.smooth_detKernelVectorAction`,
  `TauCeti.GeneralSpin.surjective_detKernelVectorAction`,
  `TauCeti.GeneralSpin.smooth_dicksonKernelVectorAction` and
  `TauCeti.GeneralSpin.surjective_dicksonKernelVectorAction`: the vector action is smooth and
  surjective as a morphism of schemes.
* `TauCeti.GeneralSpin.isIso_kernelFppfQuotientHom_detKernelVectorActionMap` and
  `TauCeti.GeneralSpin.isIso_kernelFppfQuotientHom_dicksonKernelVectorActionMap`: `SO(q)` is the
  fppf quotient of `GSpin(q)` by the kernel of the vector action.
* `TauCeti.GeneralSpin.algebraSmooth_coordinateHopfAlgebra` and
  `TauCeti.GeneralSpin.smooth_groupScheme`: `GSpin(q)` is smooth over `R`, in every rank.

## Implementation notes

The kernel `𝔾_m` is flat, so by
`CommHopfAlgCat.Hom.faithfullyFlat_of_forall_isMaximal_exists_comp_eq_algebraMap` the vector action
is faithfully flat as soon as every closed point of `SO(q)` is in the image of a flat morphism
`Spec B → SO(q)` which lifts to `GSpin(q)`. Let `S` be a faithfully flat `R`-algebra which splits
`q`. For `B` we take a local ring of `SO(q) × Spec S`. It is a local ring over which `q` is split,
and there the lift exists by the Skolem–Noether theorem
(`TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LocalRing`). Nothing is reduced to geometric fibres,
and neither smoothness nor flatness of `GSpin(q)` is known in advance.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, for the exact sequence: (C.4.1) with
  Lemma C.4.1 (p. 336) and p. 338 in even rank, and Propositions C.4.6 and C.4.10 (pp. 340, 344) in
  odd rank.
-/

public section

open CategoryTheory CliffordAlgebra WithConv Matrix
open CommHopfAlgCat (mkQuotient mkQuotient_surjective)
open TauCeti.CommHopfAlgCat (kernelHopfIdeal kernelHopfIdeal_comp_of_surjective IsShortExact)
open QuadraticForm (baseChangeForm IsDiscrNondegenerate IsFlatLocallySplit IsSplitting
  isFlatLocallySplit_iff isFlatLocallySplit_iff_isDiscrNondegenerate)
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.GeneralSpin

universe u w

variable {R : Type u} [CommRing R] {n N : ℕ}

/-! ### Lifting points -/

section Points

variable {q : QuadraticForm R (Fin n → R)} (b : Module.Basis (Fin N) R (CliffordAlgebra q))
  {A : Type w} [CommRing A] [Algebra R A]

/-- **A point `p` of `O(q)` lifts to `GSpin(q)` exactly when it is conjugation by an element of the
special Clifford group** of `q_A`. -/
theorem exists_toConv_comp_vectorActionMap_eq_iff
    (p : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R A)) :
    (∃ g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A),
      toConv (g.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b)) = p) ↔
      ∃ u ∈ specialCliffordGroup (baseChangeForm q A), ∀ v : Fin n → A,
        ι (baseChangeForm q A) (((QuadraticOrthogonal.pointsMulEquiv R n q A p : GL (Fin n) A) :
          Matrix (Fin n) (Fin n) A) *ᵥ v) = u * ι (baseChangeForm q A) v * ↑u⁻¹ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (pointsMulEquiv b A g).property, ι_mulVec_toConv_comp_vectorActionMap b g⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨(pointsMulEquiv b A).symm ⟨u, hu⟩,
      (QuadraticOrthogonal.pointsMulEquiv R n q A).injective (Subtype.ext (Units.ext ?_))⟩
    refine Matrix.mulVec_injective (funext fun v ↦
      ι_injective_of_projective (baseChangeForm q A) ?_)
    rw [ι_mulVec_toConv_comp_vectorActionMap, h, MulEquiv.apply_symm_apply]

variable {P : GL (Fin n) A}

/-- Over a local ring which splits `q`, a point of `O(q)` of determinant one lifts to `GSpin(q)`,
for `q` of odd rank. -/
private theorem exists_toConv_comp_vectorActionMap_eq_of_det_eq_one [IsLocalRing A] (hn : Odd n)
    (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R A))
    (hp : ((QuadraticOrthogonal.pointsMulEquiv R n q A p : GL (Fin n) A) :
      Matrix (Fin n) (Fin n) A).det = 1) :
    ∃ g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A),
      toConv (g.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b)) = p := by
  obtain ⟨m, rfl⟩ := hn
  rw [exists_toConv_comp_vectorActionMap_eq_iff]
  let g := QuadraticMap.orthogonalGroupEquivIsometryEquiv _
    (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R _ q A p)
  have hg (v : Fin (2 * m + 1) → A) : g v =
      ((QuadraticOrthogonal.pointsMulEquiv R (2 * m + 1) q A p : GL (Fin (2 * m + 1)) A) :
        Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) A) *ᵥ v := by
    rw [QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv,
      QuadraticOrthogonal.pointsMulEquivOrthogonalGroup_apply]
  obtain ⟨u, hu, h⟩ :=
    exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_isometryEquiv_splitOddForm
      (hP.isometryEquiv.trans (splitFormOddIsometryEquiv A m)) g <| by
        rw [← hp, ← Matrix.det_mulVecLin]
        exact congrArg LinearMap.det (LinearMap.ext hg)
  exact ⟨u, hu, fun v ↦ by rw [← hg, h]⟩

end Points

section PointsEven

variable [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (b : Module.Basis (Fin N) R (CliffordAlgebra q)) {A : Type w} [CommRing A] [Algebra R A]
  {P : GL (Fin (2 * n)) A}

/-- Over a local ring which splits `q`, a point of `SO(q)`, the kernel of the Dickson invariant,
lifts to `GSpin(q)`, for `q` of positive even rank. -/
private theorem exists_toConv_comp_vectorActionMap_eq_of_mem_quotientPointsSubgroup [IsLocalRing A]
    (hq : IsFlatLocallySplit q) (hP : IsSplitting q P)
    {p : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)}
    (hp : p ∈ CommHopfAlgCat.quotientPointsSubgroup _
      (QuadraticOrthogonal.dicksonKernelHopfIdeal hq) (CommAlgCat.of R A)) :
    ∃ g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A),
      toConv (g.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q →ₐ[R] coordinateHopfAlgebra b)) =
          p := by
  rw [exists_toConv_comp_vectorActionMap_eq_iff]
  rw [QuadraticOrthogonal.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff,
    QuadraticOrthogonal.dicksonMap_delta_eq_splitEvenDickson hq hP] at hp
  refine exists_mem_specialCliffordGroup_forall_ι_eq_conj_of_isometryEquiv_splitEvenForm
    (hP.isometryEquiv.trans (splitFormIsometryEquiv A n)) hp fun v ↦ ?_
  rw [QuadraticOrthogonal.splitPointsMulEquiv_apply,
    QuadraticOrthogonal.coe_pointsMulEquiv_splitConj]
  simp only [QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.symm_apply_apply,
    QuadraticForm.IsSplitting.isometryEquiv_apply, Matrix.mulVec_mulVec]
  rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel_right, Matrix.GeneralLinearGroup.coe_mul]

end PointsEven

/-! ### The short exact sequence -/

section Cover

variable {q : QuadraticForm R (Fin n → R)} (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- Let `f : H ⟶ O(GSpin(q))` be a morphism with the same kernel as the vector action. If every
point of `Spec H` with values in a local ring which splits `q` lifts to `GSpin(q)`, then `f` is
faithfully flat. -/
private theorem faithfullyFlat_of_forall_isLocalRing_exists_comp_eq (hq : IsDiscrNondegenerate q)
    {H : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ coordinateHopfAlgebra b)
    (hf : kernelHopfIdeal f = kernelHopfIdeal (vectorActionMap b))
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] [IsLocalRing A] (P : GL (Fin n) A),
      IsSplitting q P → ∀ y : H →ₐ[R] A, ∃ z : coordinateHopfAlgebra b →ₐ[R] A,
        z.comp (f.hom : H →ₐ[R] coordinateHopfAlgebra b) = y) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hker : Module.Flat R (coordinateHopfAlgebra b ⧸ (kernelHopfIdeal f).toIdeal) := by
    have := isIso_scalarVectorActionKernelMap b hq
    rw [hf]
    exact .of_linearEquiv (M := R[T;T⁻¹])
      (CommHopfAlgCat.ofIso (asIso (scalarVectorActionKernelMap b))).toAlgEquiv.toLinearEquiv
  obtain ⟨S, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp
    (isFlatLocallySplit_iff_isDiscrNondegenerate.mpr hq)
  refine f.faithfullyFlat_of_forall_isMaximal_exists_comp_eq_algebraMap fun m hm ↦ ?_
  -- a prime `Q` of `H ⊗ S` over `m`; the local ring there is flat over `H` and splits `q`
  obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := H) (B := H ⊗[R] S)
    ⟨m, hm.isPrime⟩
  let B := Localization.AtPrime Q.asIdeal
  have hB : Module.Flat (H ⊗[R] S) B := IsLocalization.flat B Q.asIdeal.primeCompl
  let φ : H →ₐ[R] B := IsScalarTower.toAlgHom R H B
  let ψ : S →ₐ[R] B :=
    (IsScalarTower.toAlgHom R (H ⊗[R] S) B).comp Algebra.TensorProduct.includeRight
  obtain ⟨z, hz⟩ := h B _ (hP.map ψ) φ
  refine ⟨B, inferInstance, inferInstance, IsLocalRing.closedPoint B, ?_, .trans H (H ⊗[R] S) B,
    z, congrArg AlgHom.toRingHom hz⟩
  rw [IsScalarTower.algebraMap_eq H (H ⊗[R] S) B, ← Ideal.comap_comap]
  refine (congrArg (Ideal.comap _) (IsLocalization.AtPrime.under_maximalIdeal B Q.asIdeal)).trans ?_
  exact congrArg PrimeSpectrum.asIdeal hQ

/-- A faithfully flat morphism with the same kernel as the vector action forms a short exact
sequence with the scalars. -/
private theorem isShortExact_of_kernelHopfIdeal_eq (hq : IsDiscrNondegenerate q)
    {H : _root_.CommHopfAlgCat.{u} R} {f : H ⟶ coordinateHopfAlgebra b}
    (hf : kernelHopfIdeal f = kernelHopfIdeal (vectorActionMap b))
    (hflat : f.hom.toAlgHom.toRingHom.FaithfullyFlat) : IsShortExact f (scalarMap b) := by
  have := isIso_scalarVectorActionKernelMap b hq
  refine (CommHopfAlgCat.isShortExact_iff_exists_iso f _).mpr ⟨hflat, ?_⟩
  rw [hf]
  exact ⟨asIso (scalarVectorActionKernelMap b), mkQuotient_comp_scalarVectorActionKernelMap b⟩

/-- In a short exact sequence starting with the scalars `𝔾_m ⟶ GSpin(q)`, the quotient map is
smooth, since `𝔾_m` is. -/
private theorem smooth_of_isShortExact {H : _root_.CommHopfAlgCat.{u} R}
    {f : H ⟶ coordinateHopfAlgebra b} (h : IsShortExact f (scalarMap b)) :
    f.hom.toAlgHom.toRingHom.Smooth :=
  h.smooth_iff_algebraSmooth.mpr (inferInstanceAs (Algebra.Smooth R R[T;T⁻¹]))

/-- In a short exact sequence starting with the scalars `𝔾_m ⟶ GSpin(q)`, the quotient map is a
smooth and surjective morphism of schemes. -/
private theorem smooth_and_surjective_hopfSpec_map {H : _root_.CommHopfAlgCat.{u} R}
    {f : H ⟶ coordinateHopfAlgebra b} (h : IsShortExact f (scalarMap b)) :
    AlgebraicGeometry.Smooth
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map f.op).hom.hom.left ∧
      AlgebraicGeometry.Surjective
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map f.op).hom.hom.left := by
  rw [hopfSpec_map_hom_hom_left]
  exact ⟨(AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
      (smooth_of_isShortExact b h),
    ((AlgebraicGeometry.flat_and_surjective_SpecMap_iff _).mpr h.faithfullyFlat).2⟩

end Cover

/-! ### Odd rank -/

section Odd

variable {q : QuadraticForm R (Fin n → R)} (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The vector actions of `GSpin(q)` to `ker(det)` and to `O(q)` have the same kernel. -/
theorem kernelHopfIdeal_detKernelVectorActionMap :
    kernelHopfIdeal (detKernelVectorActionMap b) = kernelHopfIdeal (vectorActionMap b) := by
  rw [← kernelHopfIdeal_comp_of_surjective _ (mkQuotient_surjective _ _)
      (detKernelVectorActionMap b), mkQuotient_comp_detKernelVectorActionMap,
    kernelHopfIdeal_comp_of_surjective _ (mkQuotient_surjective _ _)]

/-- **`GSpin(q)(A) → SO(q)(A)` is surjective for every local `R`-algebra `A` which splits `q`**, for
`q` of odd rank. -/
theorem exists_comp_detKernelVectorActionMap_eq {A : Type w} [CommRing A] [Algebra R A]
    [IsLocalRing A] (hn : Odd n) {P : GL (Fin n) A} (hP : IsSplitting q P)
    (y : QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R n q →ₐ[R] A) :
    ∃ z : coordinateHopfAlgebra b →ₐ[R] A,
      z.comp ((detKernelVectorActionMap b).hom :
        QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R n q →ₐ[R] _) = y := by
  let τ := mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
    (QuadraticOrthogonal.detKernelHopfIdeal R n q)
  let τ₀ := mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
    (QuadraticOrthogonal.definingHopfIdeal R n q)
  let σ := CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R n)
    (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R n q)
  have hσ : τ₀ ≫ σ = τ := CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe _ _
  let p : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R A) :=
    toConv (y.comp (σ.hom : QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] _))
  -- the points `y` of `SO(q)` and `p` of `O(q)` have the same image in `GLₙ`
  have hy : (p.ofConv.comp (τ₀.hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
        QuadraticOrthogonal.coordinateHopfAlgebra R n q)) =
      y.comp (τ.hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
        QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R n q) := by
    rw [ofConv_toConv, ← hσ, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom,
      AlgHom.comp_assoc]
  have hp : (QuadraticOrthogonal.pointsMulEquiv R n q A p : GL (Fin n) A) =
      QuadraticOrthogonal.detKernelPointsMulEquiv R n q A (toConv y) := by
    rw [← QuadraticOrthogonal.pointsMulEquiv_coe, ← QuadraticOrthogonal.detKernelPointsMulEquiv_coe,
      CommHopfAlgCat.quotientPointsHom_apply, CommHopfAlgCat.quotientPointsHom_apply, hy]
  obtain ⟨g, hg⟩ := exists_toConv_comp_vectorActionMap_eq_of_det_eq_one b hn hP p <| by
    rw [hp]
    exact ((QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff _).mp (Subtype.property _)).2
  -- the vector actions to `SO(q)` and `O(q)` agree on `GLₙ`
  have hτ : ((detKernelVectorActionMap b).hom : _ →ₐ[R] coordinateHopfAlgebra b).comp
        (τ.hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
          QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R n q) =
      ((vectorActionMap b).hom : _ →ₐ[R] coordinateHopfAlgebra b).comp
        (τ₀.hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
          QuadraticOrthogonal.coordinateHopfAlgebra R n q) := by
    have h := congrArg (fun φ : GeneralLinear.coordinateHopfAlgebra R n ⟶ coordinateHopfAlgebra b ↦
      φ.hom.toAlgHom) (mkQuotient_comp_detKernelVectorActionMap b)
    simpa only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom] using h
  exact ⟨g.ofConv, (AlgHom.cancel_right (mkQuotient_surjective _
    (QuadraticOrthogonal.detKernelHopfIdeal R n q))).mp <| by
      rw [← hg, ofConv_toConv, AlgHom.comp_assoc, ← hτ, ← AlgHom.comp_assoc] at hy
      exact hy⟩

/-- **The exact sequence `1 → 𝔾_m → GSpin(q) → SO(q) → 1`** of affine groups over `R`, for `q`
nondegenerate of odd rank. -/
theorem isShortExact_detKernelVectorActionMap_scalarMap (hn : Odd n)
    (hq : IsDiscrNondegenerate q) :
    IsShortExact (detKernelVectorActionMap b) (scalarMap b) :=
  isShortExact_of_kernelHopfIdeal_eq b hq (kernelHopfIdeal_detKernelVectorActionMap b) <|
    faithfullyFlat_of_forall_isLocalRing_exists_comp_eq b hq _
      (kernelHopfIdeal_detKernelVectorActionMap b) fun _ _ _ _ _ hP y ↦
        exists_comp_detKernelVectorActionMap_eq b hn hP y

/-- The coordinate morphism of the vector action `GSpin(q) ⟶ SO(q)` is smooth, for `q`
nondegenerate of odd rank. -/
theorem smooth_detKernelVectorActionMap (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    (detKernelVectorActionMap b).hom.toAlgHom.toRingHom.Smooth :=
  smooth_of_isShortExact b (isShortExact_detKernelVectorActionMap_scalarMap b hn hq)

/-- **`SO(q)` is the fppf quotient of `GSpin(q)` by the kernel of the vector action**, which is the
group of scalars `𝔾_m`, for `q` nondegenerate of odd rank. -/
theorem isIso_kernelFppfQuotientHom_detKernelVectorActionMap (hn : Odd n)
    (hq : IsDiscrNondegenerate q) :
    IsIso (CommHopfAlgCat.kernelFppfQuotientHom (detKernelVectorActionMap b)) :=
  CommHopfAlgCat.isIso_kernelFppfQuotientHom _
    (isShortExact_detKernelVectorActionMap_scalarMap b hn hq).faithfullyFlat
    (smooth_detKernelVectorActionMap b hn hq).finitePresentation

/-- **The vector action `GSpin(q) ⟶ SO(q)` is a smooth morphism**, for `q` nondegenerate of odd
rank. -/
theorem smooth_detKernelVectorAction (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    AlgebraicGeometry.Smooth (detKernelVectorAction b).hom.hom.left := by
  rw [detKernelVectorAction_def]
  exact (smooth_and_surjective_hopfSpec_map b
    (isShortExact_detKernelVectorActionMap_scalarMap b hn hq)).1

/-- **The vector action `GSpin(q) ⟶ SO(q)` is a surjective morphism of schemes**, for `q`
nondegenerate of odd rank. -/
theorem surjective_detKernelVectorAction (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    AlgebraicGeometry.Surjective (detKernelVectorAction b).hom.hom.left := by
  rw [detKernelVectorAction_def]
  exact (smooth_and_surjective_hopfSpec_map b
    (isShortExact_detKernelVectorActionMap_scalarMap b hn hq)).2

end Odd

/-! ### Positive even rank -/

section Even

variable [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)} (hq : IsFlatLocallySplit q)
  (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The vector actions of `GSpin(q)` to `SO(q)` and to `O(q)` have the same kernel. -/
theorem kernelHopfIdeal_dicksonKernelVectorActionMap :
    kernelHopfIdeal (dicksonKernelVectorActionMap hq b) = kernelHopfIdeal (vectorActionMap b) := by
  rw [← kernelHopfIdeal_comp_of_surjective _ (mkQuotient_surjective _ _)
      (dicksonKernelVectorActionMap hq b), mkQuotient_comp_dicksonKernelVectorActionMap]

/-- **`GSpin(q)(A) → SO(q)(A)` is surjective for every local `R`-algebra `A` which splits `q`**, for
`q` of positive even rank. -/
theorem exists_comp_dicksonKernelVectorActionMap_eq {A : Type w} [CommRing A] [Algebra R A]
    [IsLocalRing A] {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (y : QuadraticOrthogonal.dicksonKernelCoordinateHopfAlgebra hq →ₐ[R] A) :
    ∃ z : coordinateHopfAlgebra b →ₐ[R] A,
      z.comp ((dicksonKernelVectorActionMap hq b).hom :
        QuadraticOrthogonal.dicksonKernelCoordinateHopfAlgebra hq →ₐ[R] _) = y := by
  obtain ⟨g, hg⟩ := exists_toConv_comp_vectorActionMap_eq_of_mem_quotientPointsSubgroup b hq hP
    (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _
      (QuadraticOrthogonal.dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) (toConv y))
  refine ⟨g.ofConv, (AlgHom.cancel_right (mkQuotient_surjective _
    (QuadraticOrthogonal.dicksonKernelHopfIdeal hq))).mp ?_⟩
  rw [CommHopfAlgCat.quotientPointsHom_apply, ← mkQuotient_comp_dicksonKernelVectorActionMap hq]
    at hg
  exact congrArg ofConv hg

/-- **The exact sequence `1 → 𝔾_m → GSpin(q) → SO(q) → 1`** of affine groups over `R`, for `q`
nondegenerate of positive even rank. -/
theorem isShortExact_dicksonKernelVectorActionMap_scalarMap :
    IsShortExact (dicksonKernelVectorActionMap hq b) (scalarMap b) :=
  have hq' := isFlatLocallySplit_iff_isDiscrNondegenerate.mp hq
  isShortExact_of_kernelHopfIdeal_eq b hq' (kernelHopfIdeal_dicksonKernelVectorActionMap hq b) <|
    faithfullyFlat_of_forall_isLocalRing_exists_comp_eq b hq' _
      (kernelHopfIdeal_dicksonKernelVectorActionMap hq b) fun _ _ _ _ _ hP y ↦
        exists_comp_dicksonKernelVectorActionMap_eq hq b hP y

/-- The coordinate morphism of the vector action `GSpin(q) ⟶ SO(q)` is smooth, for `q` nondegenerate
of positive even rank. -/
theorem smooth_dicksonKernelVectorActionMap :
    (dicksonKernelVectorActionMap hq b).hom.toAlgHom.toRingHom.Smooth :=
  smooth_of_isShortExact b (isShortExact_dicksonKernelVectorActionMap_scalarMap hq b)

/-- **`SO(q)` is the fppf quotient of `GSpin(q)` by the kernel of the vector action**, which is the
group of scalars `𝔾_m`, for `q` nondegenerate of positive even rank. -/
theorem isIso_kernelFppfQuotientHom_dicksonKernelVectorActionMap :
    IsIso (CommHopfAlgCat.kernelFppfQuotientHom (dicksonKernelVectorActionMap hq b)) :=
  CommHopfAlgCat.isIso_kernelFppfQuotientHom _
    (isShortExact_dicksonKernelVectorActionMap_scalarMap hq b).faithfullyFlat
    (smooth_dicksonKernelVectorActionMap hq b).finitePresentation

/-- **The vector action `GSpin(q) ⟶ SO(q)` is a smooth morphism**, for `q` nondegenerate
of positive even rank. -/
theorem smooth_dicksonKernelVectorAction :
    AlgebraicGeometry.Smooth (dicksonKernelVectorAction hq b).hom.hom.left := by
  rw [dicksonKernelVectorAction_def]
  exact (smooth_and_surjective_hopfSpec_map b
    (isShortExact_dicksonKernelVectorActionMap_scalarMap hq b)).1

/-- **The vector action `GSpin(q) ⟶ SO(q)` is a surjective morphism of schemes**, for `q`
nondegenerate of positive even rank. -/
theorem surjective_dicksonKernelVectorAction :
    AlgebraicGeometry.Surjective (dicksonKernelVectorAction hq b).hom.hom.left := by
  rw [dicksonKernelVectorAction_def]
  exact (smooth_and_surjective_hopfSpec_map b
    (isShortExact_dicksonKernelVectorActionMap_scalarMap hq b)).2

end Even

/-! ### Smoothness of `GSpin(q)` -/

section Smooth

variable {q : QuadraticForm R (Fin n → R)} (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- **`GSpin(q)` is smooth for a nondegenerate form `q` of any rank**, over any commutative ring and
with no assumption on `2`: it is an extension of `SO(q)` by `𝔾_m`. -/
theorem algebraSmooth_coordinateHopfAlgebra (hq : IsDiscrNondegenerate q) :
    Algebra.Smooth R (coordinateHopfAlgebra b) := by
  have : Algebra.Smooth R (_root_.CommHopfAlgCat.of R R[T;T⁻¹]) :=
    inferInstanceAs (Algebra.Smooth R R[T;T⁻¹])
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := isIso_scalarMap_of_le_one b (Nat.zero_le 1)
      exact .of_equiv (CommHopfAlgCat.ofIso (asIso (scalarMap b))).toAlgEquiv.symm
    · have : NeZero m := ⟨hm.ne'⟩
      have hq' := isFlatLocallySplit_iff_isDiscrNondegenerate.mpr hq
      have := QuadraticOrthogonal.algebraSmooth_dicksonKernelCoordinateHopfAlgebra hq'
      exact (isShortExact_dicksonKernelVectorActionMap_scalarMap hq' b).algebraSmooth
  · have := QuadraticOrthogonal.algebraSmooth_detKernelCoordinateHopfAlgebra hn hq
    exact (isShortExact_detKernelVectorActionMap_scalarMap b hn hq).algebraSmooth

/-- `GSpin(q)` lies in the class of smooth commutative Hopf algebras, for `q` nondegenerate. -/
theorem smoothCommHopfAlgProperty_coordinateHopfAlgebra (hq : IsDiscrNondegenerate q) :
    smoothCommHopfAlgProperty R (coordinateHopfAlgebra b) :=
  (smoothCommHopfAlgProperty_iff _).mpr (algebraSmooth_coordinateHopfAlgebra b hq)

/-- **The structure morphism `GSpin(q) → Spec R` is smooth**, for `q` nondegenerate of any rank. -/
theorem smooth_groupScheme (hq : IsDiscrNondegenerate q) :
    AlgebraicGeometry.Smooth (groupScheme b).X.hom :=
  (smoothAffineGroupSchemeProperty_iff _ _).mp <|
    (algebraSmooth_iff_smooth_hopfSpec R (coordinateHopfAlgebra b)).mp
      (smoothCommHopfAlgProperty_coordinateHopfAlgebra b hq)

/-- **`GSpin(q)` is faithfully flat over `R`**, for `q` nondegenerate of any rank. -/
theorem faithfullyFlat_coordinateHopfAlgebra (hq : IsDiscrNondegenerate q) :
    Module.FaithfullyFlat R (coordinateHopfAlgebra b) :=
  have := algebraSmooth_coordinateHopfAlgebra b hq
  Bialgebra.faithfullyFlat_of_flat

end Smooth

end TauCeti.GeneralSpin
