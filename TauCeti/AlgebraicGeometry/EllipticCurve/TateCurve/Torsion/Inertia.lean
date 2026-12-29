/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.AlgebraicClosure
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.Topology.Algebra.UniformRing

/-!
# Arithmetic inertia acts unipotently on Tate-curve torsion

For a Tate curve over a nonarchimedean local field `K`, every element of arithmetic inertia
satisfies `(σ - 1)² = 0` on torsion of order prime to the residue characteristic, and on the
corresponding Tate modules over the algebraic closure.

More generally, an endomorphism of an algebraic extension that contains and fixes a primitive
`m`-th root of unity acts with square-zero displacement on `m`-torsion. The spectral norm makes
the endomorphism continuous; the image of the primitive root generates the `m`-th roots of unity
in the completion as well. Injectivity of the point map descends the uniformization identity.
If the extension also contains an `m`-th root `u` of `q`, then `E_q[m]` is uniformized by products
of `m`-th roots of unity and powers of `u`, so the endomorphism is trivial on it exactly when it
fixes `u` and a primitive `m`-th root of unity.

## Main results

* `TauCeti.torsionByMap_tateCurveAt_sub_id_sq_eq_zero_of_isAlgebraic`: square-zero displacement on
  `E_q[m]` for an endomorphism fixing the `m`-th roots of unity.
* `TauCeti.torsionByMap_tateCurveAt_eq_id_iff_of_isAlgebraic`: the criterion for trivial action on
  `E_q[m]`.
* `TauCeti.torsionByMap_tateCurveAt_sub_id_sq_eq_zero_of_mem_inertiaSubgroup`: arithmetic inertia
  acts on `E_q[m]` with square-zero displacement.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, V.3 and V.6.
* J.-P. Serre, *Local Fields*, Chapter II, §2 and Chapter III, §5.
-/

public noncomputable section

open UniformSpace ValuativeRel WeierstrassCurve WeierstrassCurve.Affine
open scoped _root_.AddSubgroup

namespace TauCeti

section AlgebraicExtension

universe v

variable {K : Type*} {L : Type v} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [DecidableEq L]
  (q : Kˣ) (hq : ‖(q : K)‖ < 1)

open scoped Classical in
/-- An algebraic extension `L` embeds in a complete ultrametric one, to which every endomorphism
extends continuously, and in which the uniformization sends units of `L` to points over `L`. -/
private theorem exists_completion_algHom (σ : L →ₐ[K] L) :
    ∃ (C : Type v) (_ : NormedField C) (_ : NormedAlgebra K C) (_ : CompleteSpace C)
      (_ : IsUltrametricDist C) (ι : L →ₐ[K] C) (τ : C →ₐ[K] C),
      Continuous τ ∧ τ.comp ι = ι.comp σ ∧ ∀ y : Lˣ, ∃ Q : ((tateCurveAt q hq)⁄L).toAffine.Point,
        Point.map ι Q = tateUnitHom C q hq (.ofMul (Units.map (ι : L →* C) y)) := by
  let : NontriviallyNormedField K := .ofNormNeOne ⟨(q : K), q.ne_zero, hq.ne⟩
  let : NormedField L := spectralNorm.normedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  have : IsUltrametricDist (Completion L) := .of_normedAlgebra K
  let ι := IsScalarTower.toAlgHom K L (Completion L)
  have hι (x : L) : ι x = (x : Completion L) := by
    rw [IsScalarTower.coe_toAlgHom', Completion.algebraMap_def, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hιc : Continuous ι := (Completion.continuous_coe L).congr fun x ↦ (hι x).symm
  have hσ : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ fun x ↦ by
    simp only [NormedAlgebra.norm_eq_spectralNorm K, σ.spectralNorm_map]).continuous
  refine ⟨Completion L, inferInstance, inferInstance, inferInstance, inferInstance, ι,
    Completion.mapAlgHom σ hσ, Completion.continuous_mapAlgHom σ hσ, ?_, fun y ↦ ?_⟩
  · ext x
    simp only [AlgHom.comp_apply, hι, Completion.mapAlgHom_coe]
  · -- `y` lies in a finite extension `M` of `K`, which is complete, so has its own uniformization
    let M := IntermediateField.adjoin K {(y : L)}
    have : FiniteDimensional K M :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have : CompleteSpace M := FiniteDimensional.completeSpace K M
    have : IsUltrametricDist M := .of_normedAlgebra K
    let z : Mˣ := Units.mk0 ⟨y, IntermediateField.mem_adjoin_simple_self K _⟩ fun h ↦
      y.ne_zero (congrArg Subtype.val h)
    refine ⟨Point.map M.val (tateUnitHom M q hq (.ofMul z)), ?_⟩
    rw [Point.map_map, map_tateUnitHom q hq (ι.comp M.val) (hιc.comp continuous_subtypeVal)]
    exact congrArg (fun w ↦ tateUnitHom _ q hq (.ofMul w)) (Units.ext rfl)

/-- An endomorphism of an algebraic extension fixing a primitive `m`-th root of unity acts
with square-zero displacement on the `m`-torsion of a Tate curve over that extension. -/
theorem torsionByMap_tateCurveAt_sub_id_sq_eq_zero_of_isAlgebraic {m : ℕ} [NeZero m]
    (σ : L →ₐ[K] L) {η : L} (hη : IsPrimitiveRoot η m) (hfix : σ η = η) :
    (torsionByMap (m : ℤ) (Point.map (W' := (tateCurveAt q hq).toAffine) σ).toIntLinearMap -
      LinearMap.id) ^ 2 = 0 := by
  classical
  obtain ⟨C, _, _, _, _, ι, τ, hτ, heq, -⟩ := exists_completion_algHom q hq σ
  have hηC : IsPrimitiveRoot (ι η) m := hη.map_of_injective ι.injective
  have hroots := (hηC.forall_restrictRootsOfUnity_eq_self_iff τ).2
    (show τ (ι η) = ι η by rw [← AlgHom.comp_apply, heq, AlgHom.comp_apply, hfix])
  have hcomm (P : ((tateCurveAt q hq)⁄L).toAffine.Point) :
      Point.map τ (Point.map ι P) = Point.map ι (Point.map σ P) := by
    rw [Point.map_map, Point.map_map, heq]
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  apply Point.map_injective (f := ι)
  have h := congrArg Subtype.val <| LinearMap.congr_fun
    (torsionByMap_tateCurveAt_sub_id_sq_eq_zero q hq m τ hτ hroots)
    (torsionByMap (m : ℤ) (Point.map ι).toIntLinearMap P)
  -- Evaluate both displacement operators on points, then commute the coefficient maps.
  simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
    AddSubgroupClass.coe_sub, coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap,
    LinearMap.zero_apply, ZeroMemClass.coe_zero] at h ⊢
  simpa only [map_sub (Point.map ι), ← hcomm, map_zero] using h

omit [Algebra.IsAlgebraic K L] in
/-- The torsion of `E_q` over a complete extension `C` is uniformized by products `η ^ i * u ^ a`,
so it comes from any subextension `L` containing `η` and `u` whose units uniformize points over
`L`. -/
private theorem exists_map_eq_of_zsmul_eq_zero {C : Type*} [NormedField C]
    [NormedAlgebra K C] [CompleteSpace C] [IsUltrametricDist C] [DecidableEq C] (ι : L →ₐ[K] C)
    (hlift : ∀ y : Lˣ, ∃ Q : ((tateCurveAt q hq)⁄L).toAffine.Point,
      Point.map ι Q = tateUnitHom C q hq (.ofMul (Units.map (ι : L →* C) y)))
    {m : ℕ} [NeZero m] {η : L} (hη : IsPrimitiveRoot η m) {u : Lˣ}
    (hu : (u : L) ^ m = algebraMap K L q) {P : ((tateCurveAt q hq)⁄C).toAffine.Point}
    (hP : (m : ℤ) • P = 0) :
    ∃ Q : ((tateCurveAt q hq)⁄L).toAffine.Point, Point.map ι Q = P := by
  obtain ⟨x, rfl⟩ := tateUnitHom_surjective C q hq P
  rw [← map_zsmul, tateUnitHom_eq_zero_iff, toMul_zsmul, zpow_natCast] at hP
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hP
  have ha' : (x.toMul : C) ^ m = (ι u ^ a) ^ m := by
    rw [← zpow_natCast (ι u ^ a), zpow_comm, zpow_natCast, ← map_pow, hu, ι.commutes]
    simpa using (congrArg Units.val ha).symm
  have huC : ι u ^ a ≠ 0 := zpow_ne_zero _ ((map_ne_zero ι).2 u.ne_zero)
  obtain ⟨i, -, hi⟩ := (hη.map_of_injective ι.injective).eq_pow_of_pow_eq_one
    (ξ := x.toMul / ι u ^ a) (by rw [div_pow, ha', div_self (pow_ne_zero m huC)])
  obtain ⟨Q, hQ⟩ := hlift ((hη.isUnit (NeZero.ne m)).unit ^ i * u ^ a)
  refine ⟨Q, hQ.trans (congrArg (tateUnitHom C q hq) (Additive.toMul.injective (Units.ext ?_)))⟩
  simpa [eq_div_iff huC] using hi

/-- **Triviality of the action on Tate-curve torsion.** Let `L` be an algebraic extension of `K`
containing a primitive `m`-th root of unity `η` and an `m`-th root `u` of the Tate parameter.
An endomorphism of `L` over `K` fixes every point of `E_q[m]` exactly when it fixes `η` and `u`. -/
theorem torsionByMap_tateCurveAt_eq_id_iff_of_isAlgebraic {m : ℕ} [NeZero m]
    (σ : L →ₐ[K] L) {η : L} (hη : IsPrimitiveRoot η m)
    {u : L} (hu : u ^ m = algebraMap K L q) :
    torsionByMap (m : ℤ) (Point.map (W' := (tateCurveAt q hq).toAffine) σ).toIntLinearMap =
      LinearMap.id ↔ σ η = η ∧ σ u = u := by
  classical
  obtain ⟨C, _, _, _, _, ι, τ, hτ, heq, hlift⟩ := exists_completion_algHom q hq σ
  have hcomp (x : L) : τ (ι x) = ι (σ x) := DFunLike.congr_fun heq x
  have hcomm (P : ((tateCurveAt q hq)⁄L).toAffine.Point) :
      Point.map τ (Point.map ι P) = Point.map ι (Point.map σ P) := by
    rw [Point.map_map, Point.map_map, heq]
  have hι : Function.Injective ι := ι.injective
  have hηC : IsPrimitiveRoot (ι η) m := hη.map_of_injective hι
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact q.ne_zero ((algebraMap K L).injective (by rw [← hu, zero_pow (NeZero.ne m), map_zero]))
  lift u to Lˣ using hu0.isUnit
  let U : Cˣ := Units.map (ι : L →* C) u
  have huC : U ^ m = Units.map (algebraMap K C : K →* C) q :=
    Units.ext <| by simp [U, ← map_pow, hu]
  -- The torsion of `E_q` does not grow from `L` to `C`, so `σ` is trivial on it iff `τ` is.
  have key : torsionByMap (m : ℤ)
      (Point.map (W' := (tateCurveAt q hq).toAffine) σ).toIntLinearMap = LinearMap.id ↔
      torsionByMap (m : ℤ)
        (Point.map (W' := (tateCurveAt q hq).toAffine) τ).toIntLinearMap = LinearMap.id := by
    simp only [LinearMap.ext_iff, Subtype.ext_iff, coe_torsionByMap_apply,
      AddMonoidHom.coe_toIntLinearMap, LinearMap.id_apply]
    refine ⟨fun h P ↦ ?_, fun h P ↦ Point.map_injective (f := ι) ?_⟩
    · have hP : (m : ℤ) • (P : ((tateCurveAt q hq)⁄C).toAffine.Point) = 0 :=
        (Submodule.mem_torsionBy_iff _ _).1 P.property
      obtain ⟨Q, hQ⟩ := exists_map_eq_of_zsmul_eq_zero q hq ι hlift hη hu hP
      have hQm : Q ∈ AddSubgroup.torsionBy ((tateCurveAt q hq)⁄L).toAffine.Point (m : ℤ) := by
        refine (Submodule.mem_torsionBy_iff _ _).2 (Point.map_injective (f := ι) ?_)
        rw [map_zsmul, hQ, hP, map_zero]
      rw [← hQ, hcomm, h ⟨Q, hQm⟩]
    · have := h (torsionByMap (m : ℤ) (Point.map ι).toIntLinearMap P)
      simpa only [coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap, hcomm] using this
  rw [key, torsionByMap_tateCurveAt_eq_id_iff q hq m _ huC τ hτ,
    hηC.forall_restrictRootsOfUnity_eq_self_iff, hcomp, hι.eq_iff, Units.ext_iff]
  simp [U, hcomp, hι.eq_iff]

/-- An automorphism of an algebraic extension that fixes a primitive root at every `ℓ`-power
level acts with square-zero displacement on the `ℓ`-adic Tate module of a Tate curve. -/
theorem tateModuleGaloisRepresentation_tateCurveAt_sub_one_sq_eq_zero_of_isAlgebraic
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : L ≃ₐ[K] L)
    (hζ : ∀ n : ℕ, ∃ η : L, IsPrimitiveRoot η (ℓ ^ n) ∧ σ η = η) :
    ((tateCurveAt q hq).tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  apply (tateCurveAt q hq).tateModuleGaloisRepresentation_sub_one_sq_eq_zero σ
  intro n
  let : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨η, hη, hfix⟩ := hζ n
  exact torsionByMap_tateCurveAt_sub_id_sq_eq_zero_of_isAlgebraic q hq σ.toAlgHom hη hfix

end AlgebraicExtension

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] [DecidableEq (AlgebraicClosure K)]
  (q : Kˣ) (hq : ‖(q : K)‖ < 1)

/-- Arithmetic inertia has square-zero displacement on the prime-to-residue-characteristic
`m`-torsion of a Tate curve over the algebraic closure. -/
theorem torsionByMap_tateCurveAt_sub_id_sq_eq_zero_of_mem_inertiaSubgroup {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    (torsionByMap (m : ℤ)
      (Point.map (W' := (tateCurveAt q hq).toAffine) σ.toAlgHom).toIntLinearMap -
        LinearMap.id) ^ 2 = 0 := by
  let : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  let := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K hm
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) m
  exact torsionByMap_tateCurveAt_sub_id_sq_eq_zero_of_isAlgebraic q hq σ.toAlgHom hη
    (apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hm hη.pow_eq_one)

/-- Arithmetic inertia acts unipotently of index at most two on the prime-to-residue-
characteristic Tate module of a Tate curve over the algebraic closure. -/
theorem tateModuleGaloisRepresentation_tateCurveAt_sub_one_sq_eq_zero_of_mem_inertiaSubgroup
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    ((tateCurveAt q hq).tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  apply tateModuleGaloisRepresentation_tateCurveAt_sub_one_sq_eq_zero_of_isAlgebraic
  intro n
  let := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K (hℓ.pow_left n)
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (ℓ ^ n)
  exact ⟨η, hη, apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ (hℓ.pow_left n) hη.pow_eq_one⟩

end TauCeti
