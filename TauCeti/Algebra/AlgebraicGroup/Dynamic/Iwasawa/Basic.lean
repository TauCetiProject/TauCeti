/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FieldPoints
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.Reduction
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.Geometric
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Stabilizer
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Affine
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.Henselian.SmoothSection
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The Iwasawa decomposition for a dynamic parabolic subgroup

Let `R` be a henselian discrete valuation ring with finite residue field and fraction field `K`, for
example the ring of integers of a nonarchimedean local field. Let `G` be a smooth affine group over
`R` with connected fibres, and let `λ` be a cocharacter of `G` over `R` whose dynamic subgroup
`P(λ)` is a parabolic subgroup of `G`. Then `G(K) = G(R) P(λ)(K)`
(`TauCeti.Cocharacter.exists_mapValue_ofId_mul_eq`,
`TauCeti.Cocharacter.integralPoints_mul_parabolic_eq_univ`).

For a reductive group scheme `G` the subgroup `G(R)` is a hyperspecial maximal compact subgroup of
`G(K)`. No splitting assumption is made, and the proof uses no Bruhat–Tits building. For Chevalley
groups, a proof by root subgroups over more general valuation rings is in
`TauCeti/Algebra/AlgebraicGroup/Chevalley/BruhatTits/Iwasawa.lean`.

Let `g ∈ G(K)`, and let `f` be a parabolic semi-invariant function for `λ`.

* There is a valuation ring `V` dominating `R`, with algebraically closed fraction field `L`, and a
  generic point of `G` over `V` with generic reduction. It gives `g = h p` with `h ∈ G(V)` and
  `p ∈ P(λ)(L)` (`TauCeti.Cocharacter.IsParabolicSemiInvariant.exists_mapValue_mul_eq_mapValue`).
* Let `κ` be the residue field of `R`. The function `x ↦ f(x h)` on the special fibre is a constant
  multiple of a function defined over `κ`, so `h⁻¹ Frob(h)` lies in the stabilizer `P(λ)` of `f`. By
  Lang's theorem for the connected group `P(λ)` over `κ`, the coset `h P(λ)` contains the reduction
  of a point `y ∈ G(κ)`, which lifts to `G(R)`.
* Now `y⁻¹ h` reduces into `P(λ)`, so it lies in the big cell. Hence `y⁻¹ g = u q` with
  `u ∈ U(-λ)(K)` integral over `V` and `q ∈ P(λ)(K)`. As `K ∩ V = R`, this gives `g = (y u) q` with
  `y u ∈ G(R)`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3.
-/

public section

open scoped Pointwise TensorProduct
open WithConv TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra IsLocalRing

universe u

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R}

section FiniteField

variable {κ k : Type u} [Field κ] [Finite κ] [Field k] [IsAlgClosed k] [Algebra R κ] [Algebra R k]
  [Algebra κ k] [IsScalarTower R κ k] [Algebra.Smooth R H]

/-- **Rational points of a coset of the parabolic subgroup.** Let `k` be an algebraically closed
extension of a finite field `κ`, let `h ∈ G(k)`, and suppose that `x ↦ f(x h)` is a constant
multiple of a function `F` defined over `κ`. Then the coset `h P(λ)` contains a point of `G(κ)`. -/
private theorem IsParabolicSemiInvariant.exists_inv_mul_mapValue_mem_parabolic {f : H}
    (hf : IsParabolicSemiInvariant l f) [ConnectedSpace (PrimeSpectrum (κ ⊗[R] H))]
    {h : WithConv (H →ₐ[R] k)} {F : H} {e : k} (he : e ≠ 0)
    (hF : ∀ x : WithConv (H →ₐ[R] k), x.ofConv F = e * (x * h).ofConv f) :
    ∃ y : WithConv (H →ₐ[R] κ),
      h⁻¹ * AlgHom.mapValue (IsScalarTower.toAlgHom R κ k) y ∈ parabolic k l := by
  have := Fintype.ofFinite κ
  have hc := geometricallyConnectedCommHopfAlgProperty.of_connectedSpace κ
    (.of κ (κ ⊗[R] H))
  have : ConnectedSpace (PrimeSpectrum (k ⊗[R] H)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.cancelBaseChange R κ k k H).toRingEquiv).connectedSpace_iff.mp
      (geometricallyConnectedCommHopfAlgProperty.baseChange κ k _ hc).connectedSpace
  let φ : k →ₐ[R] k := (FiniteField.frobeniusAlgHom κ k).restrictScalars R
  have hφ : Function.Bijective φ := by
    refine ⟨φ.toRingHom.injective, fun a ↦ ?_⟩
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (Fintype.card_pos (α := κ))
    exact ⟨b, by simpa [φ] using hb⟩
  let σ : k ≃ₐ[R] k := AlgEquiv.ofBijective φ hφ
  -- As `F` is defined over `κ`, the function `x ↦ f (x h)` is Frobenius invariant up to a factor.
  have hq (x : WithConv (H →ₐ[R] k)) : (x * (h⁻¹ * AlgHom.mapValue φ h)).ofConv f =
      (e / φ e) * x.ofConv f := by
    have h1 (x : WithConv (H →ₐ[R] k)) : x.ofConv F =
        φ e * (x * AlgHom.mapValue φ h).ofConv f := by
      obtain ⟨x, rfl⟩ : ∃ x', AlgHom.mapValue φ x' = x :=
        ⟨AlgHom.mapValue σ.symm.toAlgHom x, by
          rw [AlgHom.mapValue_mapValue, show φ.comp σ.symm.toAlgHom = AlgHom.id R k from
            AlgHom.ext σ.apply_symm_apply, AlgHom.mapValue_id, MonoidHom.id_apply]⟩
      rw [← map_mul, AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv,
        AlgHom.comp_apply, AlgHom.comp_apply, hF, map_mul]
    have h2 := h1 (x * h⁻¹)
    rw [hF, inv_mul_cancel_right, mul_assoc] at h2
    rw [div_mul_eq_mul_div, h2, mul_div_cancel_left₀ _ (by simpa using he)]
  have hP := hf.mem_parabolic_of_forall_apply_mul_eq _ hq
  -- Lang's theorem finds a rational point in the coset.
  have hconn :=
    (l.baseChangeCocharacter
      κ).geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
  let b {A : Type u} [CommRing A] [Algebra R A] [Algebra κ A] [IsScalarTower R κ A] :=
    AlgHom.baseChangePointsMulEquiv (k := R) (K := κ) (A := H) (R := A)
  have hFr : FiniteField.frobeniusPoints κ 1 (b h) = b (AlgHom.mapValue φ h) := by
    rw [FiniteField.frobeniusPoints_eq_mapValue, pow_one, AlgHom.mapValue_baseChangePointsMulEquiv]
  obtain ⟨y, hy⟩ := FiniteField.exists_inv_mul_mapValue_ofId_mem_of_inv_mul_frobeniusPoints_mem
    (H := .of κ (κ ⊗[R] H)) (parabolicDefiningHopfIdeal (l.baseChangeCocharacter κ)) hconn (A := k)
    (g := b h) (by
      rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal, hFr, ← map_inv, ← map_mul,
        baseChangePointsMulEquiv_mem_parabolic_iff]
      exact hP)
  obtain ⟨y, rfl⟩ := b.surjective y
  refine ⟨y, ?_⟩
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    AlgHom.mapValue_baseChangePointsMulEquiv, ← map_inv, ← map_mul,
    baseChangePointsMulEquiv_mem_parabolic_iff] at hy
  exact hy

end FiniteField

section Descent

variable [IsDomain R] [ValuationRing R] {K V L : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing V] [IsLocalRing V] [Algebra R V] [IsLocalHom (algebraMap R V)]
  [Field L] [Algebra V L] [FaithfulSMul V L] [Algebra R L] [IsScalarTower R V L] [Algebra K L]
  [IsScalarTower R K L]

/-- **Descent of the decomposition.** Let `V` be a local ring dominating the valuation ring `R`, and
suppose that `g ∈ G(K)` is `h p` with `h ∈ G(V)` and `p ∈ P(λ)(L)`. If the reduction of the coset
`h P(λ)` contains the reduction of a point `y ∈ G(R)`, then `g ∈ G(R) P(λ)(K)`. -/
private theorem exists_mapValue_mul_eq_of_mapValue_residue [Algebra.Smooth R H]
    {g : WithConv (H →ₐ[R] K)} {h : WithConv (H →ₐ[R] V)}
    {p : WithConv (H →ₐ[R] L)} (hp : p ∈ parabolic L l)
    (hg : AlgHom.mapValue (IsScalarTower.toAlgHom R V L) h * p =
      AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g) {y : WithConv (H →ₐ[R] R)}
    (hy : AlgHom.mapValue (IsScalarTower.toAlgHom R V (ResidueField V))
      (h⁻¹ * AlgHom.mapValue (Algebra.ofId R V) y) ∈ parabolic (ResidueField V) l) :
    ∃ w : WithConv (H →ₐ[R] R), ∃ q ∈ parabolic K l,
      AlgHom.mapValue (Algebra.ofId R K) w * q = g := by
  let ιV : V →ₐ[R] L := IsScalarTower.toAlgHom R V L
  let ιK : K →ₐ[R] L := IsScalarTower.toAlgHom R K L
  -- Modulo the maximal ideal of `V` the point `y⁻¹ h` lies in `P(λ)`, so it is in the big cell.
  obtain ⟨v, hv, z, hz, hvz⟩ := l.exists_unipotent_mul_parabolic_eq_of_mapValue_mk_mem
    (maximalIdeal_le_jacobson _) (x := (AlgHom.mapValue (Algebra.ofId R V) y)⁻¹ * h) (by
      rw [← inv_mem_iff, ← map_inv, mul_inv_rev, inv_inv]
      exact hy)
  -- So `y⁻¹ g` is in the big cell over `L`, hence over `K`.
  obtain ⟨u, -, q, hq, huq, huv, -⟩ :=
    l.oppositeCocharacter.exists_unipotent_mul_parabolic_eq_of_mapValue ιK
      (x := (AlgHom.mapValue (Algebra.ofId R K) y)⁻¹ * g) (unipotent_le_comap ιV hv)
      (q := AlgHom.mapValue ιV z * p) (by
        rw [BialgHom.oppositeCocharacter_oppositeCocharacter]
        exact mul_mem (parabolic_le_comap ιV hz) hp) (by
        rw [← mul_assoc, ← map_mul, hvz, map_mul, map_mul, map_inv, map_inv, mul_assoc, hg,
          AlgHom.mapValue_mapValue_ofId, AlgHom.mapValue_mapValue_ofId])
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hq
  -- The unipotent factor of `y⁻¹ g` has coordinates in `K ∩ V = R`.
  obtain ⟨w, hw⟩ := (AlgHom.range_comp_left_of_injective (A := H) (Algebra.ofId R K)
    (IsFractionRing.injective R K)).ge (show u.ofConv ∈ _ from fun a ↦ by
      refine ValuationRing.isInteger_of_isInteger_algebraMap (S := V) (L := L)
        (FaithfulSMul.algebraMap_injective V L) ?_ ⟨v.ofConv a, ?_⟩
      · rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
      · simpa [ιK, ιV] using (congrArg (fun x : WithConv (H →ₐ[R] L) ↦ x.ofConv a) huv).symm)
  refine ⟨y * toConv w, q, hq, ?_⟩
  have hw' : AlgHom.mapValue (Algebra.ofId R K) (toConv w) = u := by
    rw [AlgHom.mapValue_apply]
    exact congrArg toConv hw
  rw [map_mul, hw', mul_assoc, huq, mul_inv_cancel_left]

end Descent

/-- For a discrete valuation ring `R` with uniformizer `ϖ`, a function on `G` is divisible by `ϖ`
exactly when it vanishes on the special fibre. -/
private theorem dvd_iff_one_tmul_eq_zero [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) (a : H) :
    algebraMap R H ϖ ∣ a ↔ (1 ⊗ₜ a : ResidueField R ⊗[R] H) = 0 := by
  have h := SetLike.ext_iff.mp (Algebra.TensorProduct.ker_includeRight_of_surjective (T := H)
    (S := ResidueField R) residue_surjective) a
  rw [ResidueField.algebraMap_eq, ker_residue, hϖ.maximalIdeal_eq, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton] at h
  exact h.symm

/-- **A generic point with generic reduction.** Over a discrete valuation ring `R` with uniformizer
`ϖ`, let `G` be integral with integral special fibre. There are a valuation ring `V` dominating `R`,
with algebraically closed fraction field, and a point of `G(V)` that is injective on functions and
whose reduction is injective on the functions on the special fibre. -/
private theorem exists_valuationRing_point [IsDomain R] [IsDiscreteValuationRing R] [IsDomain H]
    [FaithfulSMul R H] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsDomain (ResidueField R ⊗[R] H)] {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ (V L : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (_ : Field L)
      (_ : IsAlgClosed L) (_ : Algebra V L) (_ : IsFractionRing V L) (_ : Algebra R V)
      (_ : Algebra R L) (_ : IsScalarTower R V L) (_ : Algebra K L) (_ : IsScalarTower R K L)
      (_ : IsLocalHom (algebraMap R V)) (x : WithConv (H →ₐ[R] V)), Function.Injective x.ofConv ∧
        ∀ F, ¬ algebraMap R H ϖ ∣ F → IsUnit (x.ofConv F) := by
  -- The special fibre is irreducible, with generic point `P`.
  let P : Ideal H := RingHom.ker
    (Algebra.TensorProduct.includeRight : H →ₐ[R] ResidueField R ⊗[R] H).toRingHom
  have hP : P.IsPrime := RingHom.ker_isPrime _
  let L := AlgebraicClosure (FractionRing H)
  let j : H →ₐ[R] L := (IsScalarTower.toAlgHom R (FractionRing H) L).comp
    (IsScalarTower.toAlgHom R H (FractionRing H))
  have hj : Function.Injective j :=
    (algebraMap (FractionRing H) L).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨V, hV, hVP⟩ := j.toRingHom.exists_valuationSubring_mem_and_mem_nonunits_iff P
    ((RingHom.injective_iff_ker_eq_bot _).mp hj ▸ bot_le)
  let i : H →+* V := j.toRingHom.codRestrict V.toSubring hV
  replace hVP (a : H) : i a ∈ maximalIdeal V ↔ (1 ⊗ₜ a : ResidueField R ⊗[R] H) = 0 :=
    ValuationSubring.coe_mem_nonunits_iff.symm.trans (hVP a)
  let : Algebra R V := (i.comp (algebraMap R H)).toAlgebra
  have hRL : Function.Injective (algebraMap R L) := by
    rw [← j.comp_algebraMap]
    exact hj.comp (FaithfulSMul.algebraMap_injective R H)
  let : Algebra K L := (IsFractionRing.lift hRL).toAlgebra
  have : IsScalarTower R V L := .of_algebraMap_eq fun r ↦ (j.commutes r).symm
  have : IsScalarTower R K L :=
    .of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hRL r).symm
  have hloc : IsLocalHom (algebraMap R V) := by
    refine ⟨fun r hr ↦ by_contra fun hu ↦ ?_⟩
    have hr' : r ∈ maximalIdeal R := hu
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hr'
    exact (mem_maximalIdeal _).mp ((hVP (algebraMap R H r)).mpr
      ((dvd_iff_one_tmul_eq_zero hϖ _).mp (map_dvd _ hr'))) hr
  let x : H →ₐ[R] V := { i with commutes' r := rfl }
  refine ⟨V, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hloc, toConv x, fun a b h ↦ hj (congrArg Subtype.val h), fun F hF ↦ ?_⟩
  by_contra hu
  refine hF ((dvd_iff_one_tmul_eq_zero hϖ F).mpr ?_)
  exact (hVP F).mp ((mem_maximalIdeal _).mpr hu)

/-- **Iwasawa decomposition.** Let `R` be a henselian discrete valuation ring with finite residue
field and fraction field `K`, let `G` be a smooth affine group over `R` with connected fibres, and
let `λ` be a cocharacter such that `P(λ)` is a parabolic subgroup of `G`. Every point of `G(K)` is
the product of a point of `G(R)` and a point of `P(λ)(K)`. -/
theorem exists_mapValue_ofId_mul_eq [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [Finite (ResidueField R)] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] H))]
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l))
    (g : WithConv (H →ₐ[R] K)) :
    ∃ w : WithConv (H →ₐ[R] R), ∃ q ∈ parabolic K l,
      AlgHom.mapValue (Algebra.ofId R K) w * q = g := by
  obtain ⟨f, hf⟩ := exists_isParabolicSemiInvariant l hl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  -- The coordinate rings of `G` and of its special fibre are domains.
  have {k : Type u} [Field k] [Algebra R k] [ConnectedSpace (PrimeSpectrum (k ⊗[R] H))] :
      IsDomain (k ⊗[R] H) :=
    have : IsReduced (k ⊗[R] H) := isReduced_of_smooth k _
    CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k (.of k (k ⊗[R] H))
  have : Module.Flat R H := inferInstance
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : H →ₐ[R] K ⊗[R] H) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  have : IsDomain H := hinj.isDomain _
  have : FaithfulSMul R H := (faithfulSMul_iff_algebraMap_injective R H).mpr <|
    Function.LeftInverse.injective (g := Coalgebra.counit (R := R)) fun r ↦ by simp
  obtain ⟨V, L, _, _, _, _, _, _, _, _, _, _, _, _, _, x, hx, hxu⟩ :=
    exists_valuationRing_point (R := R) (H := H) (K := K) hϖ
  have hϖH : ¬ IsUnit (algebraMap R H ϖ) := fun h ↦ by
    have := (dvd_iff_one_tmul_eq_zero (H := H) hϖ 1).mp h.dvd
    exact one_ne_zero this
  obtain ⟨h, p, hp, hhp, F, e, he, hF⟩ :=
    hf.exists_mapValue_mul_eq_mapValue (L := L) hϖ.ne_zero hϖH hx hxu g
  -- Reduce to the residue field of `V`, where Lang's theorem applies.
  have : IsAbsolutelyIntegrallyClosed V := .of_isIntegrallyClosed_of_isAlgClosed (K := L)
  let ρ : V →ₐ[R] ResidueField V := IsScalarTower.toAlgHom R V (ResidueField V)
  obtain ⟨y, hy⟩ := hf.exists_inv_mul_mapValue_mem_parabolic (κ := ResidueField R)
    (h := AlgHom.mapValue ρ h) (F := F) (e := residue V e)
    ((residue_ne_zero_iff_isUnit e).mpr he) fun z ↦ by
      obtain ⟨z', hz'⟩ := HenselianLocalRing.comp_surjective_of_smooth_of_algebra (S := V) z.ofConv
      obtain rfl : AlgHom.mapValue ρ (toConv z') = z := by
        rw [AlgHom.mapValue_apply]; exact congrArg toConv hz'
      rw [← map_mul, AlgHom.mapValue_apply, AlgHom.mapValue_apply]
      exact (congrArg (residue V) (hF (toConv z'))).trans (map_mul _ _ _)
  obtain ⟨y', hy'⟩ := HenselianLocalRing.comp_surjective_of_smooth_of_algebra (S := R) y.ofConv
  refine exists_mapValue_mul_eq_of_mapValue_residue (V := V) (L := L) hp hhp (y := toConv y') ?_
  have hyy : AlgHom.mapValue ρ (AlgHom.mapValue (Algebra.ofId R V) (toConv y')) =
      AlgHom.mapValue (IsScalarTower.toAlgHom R (ResidueField R) (ResidueField V)) y := by
    rw [show y = AlgHom.mapValue (Algebra.ofId R (ResidueField R)) (toConv y') by
      rw [AlgHom.mapValue_apply]; exact congrArg toConv hy'.symm]
    rw [AlgHom.mapValue_mapValue_ofId, AlgHom.mapValue_mapValue_ofId]
  rw [map_mul, map_inv, hyy]
  exact hy

/-- **Iwasawa decomposition**, for the subgroup of integral points: `G(K) = G(R) P(λ)(K)`, as
subsets of the group of points of the generic fibre `G_K`. -/
theorem integralPoints_mul_parabolic_eq_univ [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [Finite (ResidueField R)] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] H))]
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l)) :
    (IntegralModel.integralPoints R K H : Set (WithConv (K ⊗[R] H →ₐ[K] K))) *
      (parabolic K (l.baseChangeCocharacter K) : Set (WithConv (K ⊗[R] H →ₐ[K] K))) =
        Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := K)).surjective g
  obtain ⟨w, q, hq, rfl⟩ := exists_mapValue_ofId_mul_eq hl g
  rw [map_mul]
  refine Set.mul_mem_mul (IntegralModel.mem_integralPoints_iff_exists.mpr
    ⟨w, by rw [AlgHom.pointsBaseChange_def]; rfl⟩)
    ((baseChangePointsMulEquiv_mem_parabolic_iff l q).mpr hq)

end TauCeti.Cocharacter
