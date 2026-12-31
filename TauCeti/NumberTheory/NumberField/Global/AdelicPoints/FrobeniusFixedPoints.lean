/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Form
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Breve
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport

/-!
# Local and integral points of a form at almost all places

Let `G = Spec H` and `G' = Spec H'` be affine groups over a number field `K` which become isomorphic
over a finite Galois extension `L` of `K`, and suppose that the cocycle of the form `G` of `G'`
takes its values in automorphisms `γ σ` of `G'` which are defined over `K`. For instance `G` is
quasi-split, `G'` is split, and the automorphisms `γ σ` preserve a pinning of `G'`.

Let `𝓗` and `𝓗'` be integral models of `G` and `G'`. For a finite place `v` of `K` let `Breve K_v`
be the completion of the maximal unramified extension of `K_v`, let `𝒪[Breve K_v]` be its ring of
integers, and let `φ` be its Frobenius. Suppose that the models are defined away from sets `S` and
`S'` of places. The main theorem of this file says that for all but finitely many of the finite
places `v` outside `S` and `S'`, hence for almost all `v` if `S` and `S'` are finite, there is a
Frobenius element `σ` at a place of `L` above `v` such that `G(K_v)` is isomorphic to
`{x ∈ G'(Breve K_v) | φ ∘ x = x ∘ γ σ}`, and the integral points `𝓗(𝒪_v)` correspond to the points
in this group which lie in `𝓗'(𝒪[Breve K_v])`. So the pair `(G(K_v), 𝓗(𝒪_v))` is determined by
`G'`, its integral model and the automorphism `γ σ`: it consists of the fixed points of the twisted
Frobenius on `G'(Breve K_v)` and on `𝓗'(𝒪[Breve K_v])`.

Besides `S` and `S'`, the excluded places are those which ramify in `L` and those where the
isomorphism over `L` or its inverse has denominators with respect to the models. The models are
arbitrary: no smoothness or flatness is needed, since only the values of points on generators of the
coordinate algebras matter.

## Main definitions

* `BialgEquiv.twistedFrobenius γ v`: the endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of `G(Breve K_v)`.
* `IsDedekindDomain.HeightOneSpectrum.breveIntegersSubalgebra`: the ring `𝒪[Breve K_v]`, for
  `v ∉ S`, as a subalgebra of `Breve K_v` over the `S`-integers.
* `TauCeti.IntegralModel.SIntegerModel.brevePoints`: the points of a model with values in
  `𝒪[Breve K_v]`, as a subgroup of `G(Breve K_v)`.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.mapValue_mem_brevePoints_iff`: a point of `G(K_v)` lies in
  `𝓗(𝒪_v)` exactly when its image in `G(Breve K_v)` lies in `𝓗(𝒪[Breve K_v])`.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_map_brevePoints`: an isomorphism over
  `L` identifies the points of the two models with values in `𝒪[Breve K_v]` as soon as finitely many
  elements of `L` are integral in `Breve K_v`.
* `TauCeti.IntegralModel.SIntegerModel.eventually_map_localPoints_eq_fixedSubgroup_inf`:
  the description of `(G(K_v), 𝓗(𝒪_v))` by the twisted Frobenius, for almost all `v` outside `S` and
  `S'`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.4 (models and isomorphisms over almost all places).
* J. Tits, *Reductive groups over local fields*, in: Automorphic forms, representations and
  `L`-functions, Proc. Sympos. Pure Math. 33 (1979), Part 1, §1.10 and §3.8 (unramified groups).
-/

public section

open Filter IsDedekindDomain NumberField TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel
open scoped TensorProduct

/-! ### The twisted Frobenius -/

namespace BialgEquiv

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] [Field K]
  [Algebra R K] [IsFractionRing R K] {H : Type*} [Semiring H] [Bialgebra K H]

/-- The endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of the points of `G = Spec H` with values in the completed
maximal unramified extension of `K_v`, where `φ` is the Frobenius and `γ` is an automorphism of
`G`. -/
noncomputable def twistedFrobenius (γ : H ≃ₐc[K] H) (v : HeightOneSpectrum R) :
    WithConv (H →ₐ[K] Breve (v.adicCompletion K)) →*
      WithConv (H →ₐ[K] Breve (v.adicCompletion K)) :=
  γ.twistedMapValue
    ((MaxUnramifiedCompletion.frobenius (v.adicCompletion K)).restrictScalars K).toAlgHom

/-- The twisted Frobenius is an instance of `BialgEquiv.twistedMapValue`. -/
theorem twistedFrobenius_def (γ : H ≃ₐc[K] H) (v : HeightOneSpectrum R) :
    γ.twistedFrobenius v = γ.twistedMapValue
      ((MaxUnramifiedCompletion.frobenius (v.adicCompletion K)).restrictScalars K).toAlgHom :=
  (rfl)

@[simp]
theorem twistedFrobenius_apply (γ : H ≃ₐc[K] H) (v : HeightOneSpectrum R)
    (x : WithConv (H →ₐ[K] Breve (v.adicCompletion K))) (h : H) :
    (γ.twistedFrobenius v x).ofConv h =
      MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (x.ofConv (γ.symm h)) :=
  BialgEquiv.twistedMapValue_apply _ _ _ _

/-- A point `x` is fixed by the twisted Frobenius exactly when `x ∘ γ = φ ∘ x`. -/
theorem twistedFrobenius_eq_self_iff {γ : H ≃ₐc[K] H} {v : HeightOneSpectrum R}
    {x : WithConv (H →ₐ[K] Breve (v.adicCompletion K))} :
    γ.twistedFrobenius v x = x ↔
      ∀ h, x.ofConv (γ h) = MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (x.ofConv h) :=
  BialgEquiv.twistedMapValue_eq_self_iff

end BialgEquiv

/-! ### The integers of the completed unramified extension over the `S`-integers -/

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] [Field K]
  [Algebra R K] [IsFractionRing R K]

private theorem algebraMap_mem_integer_breve_iff {v : HeightOneSpectrum R}
    {x : v.adicCompletion K} :
    algebraMap (v.adicCompletion K) (Breve (v.adicCompletion K)) x ∈
      𝒪[Breve (v.adicCompletion K)] ↔ x ∈ v.adicCompletionIntegers K := by
  rw [v.mem_adicCompletionIntegers_iff_valuation_le_one, Valuation.mem_integer_iff]
  exact Valuation.HasExtension.val_map_le_one_iff _ _ x

variable {S : Set (HeightOneSpectrum R)}

variable (K) in
/-- For `v ∉ S`, the ring of integers `𝒪[Breve K_v]` of the completed maximal unramified extension
of `K_v`, as a subalgebra over the `S`-integers. -/
noncomputable def breveIntegersSubalgebra (v : HeightOneSpectrum R) (hv : v ∉ S) :
    Subalgebra (S.integer K) (Breve (v.adicCompletion K)) where
  toSubsemiring := 𝒪[Breve (v.adicCompletion K)].toSubsemiring
  algebraMap_mem' x := algebraMap_mem_integer_breve_iff.2 <|
    (v.mem_adicCompletionIntegersSubalgebra K hv).1 (Subalgebra.algebraMap_mem _ x)

@[simp]
theorem mem_breveIntegersSubalgebra (v : HeightOneSpectrum R) (hv : v ∉ S)
    {x : Breve (v.adicCompletion K)} :
    x ∈ v.breveIntegersSubalgebra K hv ↔ x ∈ 𝒪[Breve (v.adicCompletion K)] :=
  Iff.rfl

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.IntegralModel.SIntegerModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {H H' : Type u} [CommRing H] [HopfAlgebra K H] [CommRing H'] [HopfAlgebra K H']

/-! ### Points of a model with values in the integers of the completed unramified extension -/

section BrevePoints

variable {S S' : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)
  (N : SIntegerModel R K H' S')

/-- The points `𝓗(𝒪[Breve K_v])` of a model at a place `v ∉ S` with values in the ring of integers
`𝒪[Breve K_v]` of the completed maximal unramified extension `Breve K_v` of `K_v`, as a subgroup of
`G(Breve K_v)`. -/
noncomputable def brevePoints (v : HeightOneSpectrum R) (hv : v ∉ S) :
    Subgroup (WithConv (H →ₐ[K] Breve (v.adicCompletion K))) :=
  (pointsMap M.genericFiberEquiv (v.breveIntegersSubalgebra K hv)).range

/-- Unfolding lemma for `SIntegerModel.brevePoints`. -/
theorem brevePoints_def (v : HeightOneSpectrum R) (hv : v ∉ S) :
    M.brevePoints v hv = (pointsMap M.genericFiberEquiv (v.breveIntegersSubalgebra K hv)).range :=
  (rfl)

/-- A point of `G(Breve K_v)` lies in `𝓗(𝒪[Breve K_v])` exactly when its values on the image of a
generating family of the coordinate algebra `𝓗` are integral. -/
theorem mem_brevePoints_iff_of_adjoin_eq_top {v : HeightOneSpectrum R} (hv : v ∉ S)
    {s : Set M.coord} (hs : Algebra.adjoin (S.integer K) s = ⊤)
    {x : WithConv (H →ₐ[K] Breve (v.adicCompletion K))} :
    x ∈ M.brevePoints v hv ↔
      ∀ a ∈ s, x.ofConv (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ 𝒪[Breve (v.adicCompletion K)] := by
  rw [brevePoints, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    mem_mrange_pointsMap_iff_of_adjoin_eq_top _ _ hs]
  simp only [HeightOneSpectrum.mem_breveIntegersSubalgebra]

/-- A point of `G(Breve K_v)` lies in `𝓗(𝒪[Breve K_v])` exactly when its values on the image of the
coordinate algebra `𝓗` are integral. -/
theorem mem_brevePoints_iff {v : HeightOneSpectrum R} (hv : v ∉ S)
    {x : WithConv (H →ₐ[K] Breve (v.adicCompletion K))} :
    x ∈ M.brevePoints v hv ↔
      ∀ a : M.coord, x.ofConv (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ 𝒪[Breve (v.adicCompletion K)] := by
  simpa using M.mem_brevePoints_iff_of_adjoin_eq_top hv (Algebra.adjoin_univ _ _)

/-- A point of `G(K_v)` lies in `𝓗(𝒪_v)` exactly when its image in `G(Breve K_v)` lies in
`𝓗(𝒪[Breve K_v])`. -/
theorem mapValue_mem_brevePoints_iff {v : HeightOneSpectrum R} (hv : v ∉ S)
    {x : AdelicPoints.LocalPoints R K H v} :
    AlgHom.mapValue (IsScalarTower.toAlgHom K (v.adicCompletion K) (Breve (v.adicCompletion K))) x ∈
      M.brevePoints v hv ↔ x ∈ M.localPoints v hv := by
  rw [mem_brevePoints_iff, mem_localPoints_iff]
  refine forall_congr' fun a ↦ ?_
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
    IsScalarTower.toAlgHom_apply]
  exact HeightOneSpectrum.algebraMap_mem_integer_breve_iff

variable {L : Type*} [Field L] [Algebra K L] (e : L ⊗[K] H ≃ₐc[L] L ⊗[K] H')

private theorem exists_finset_forall_formPointsMulEquiv_mem_brevePoints :
    ∃ t : Finset L, ∀ (v : HeightOneSpectrum R) (hv : v ∉ S) (hv' : v ∉ S')
      [Algebra L (Breve (v.adicCompletion K))] [IsScalarTower K L (Breve (v.adicCompletion K))],
      (∀ l ∈ t, algebraMap L (Breve (v.adicCompletion K)) l ∈ 𝒪[Breve (v.adicCompletion K)]) →
      ∀ x ∈ M.brevePoints v hv, e.formPointsMulEquiv _ x ∈ N.brevePoints v hv' := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType (S'.integer K) N.coord).out
  have hM : Algebra.adjoin K (Set.range fun a : M.coord ↦ M.genericFiberEquiv (1 ⊗ₜ a)) = ⊤ :=
    Algebra.toSubmodule_eq_top.1 <| top_le_iff.1 <|
      M.span_range_genericFiberEquiv.ge.trans (Algebra.span_le_adjoin K _)
  obtain ⟨t, ht⟩ := e.exists_finset_forall_formPointsMulEquiv_apply_mem hM
    (s.image fun a ↦ N.genericFiberEquiv (1 ⊗ₜ a))
  refine ⟨t, fun v hv hv' _ _ h x hx ↦ (N.mem_brevePoints_iff_of_adjoin_eq_top hv' hs).2 ?_⟩
  intro a ha
  exact ht _ 𝒪[Breve (v.adicCompletion K)].toSubsemiring h x
    (Set.forall_mem_range.2 ((M.mem_brevePoints_iff hv).1 hx)) _ (Finset.mem_image_of_mem _ ha)

/-- Let `M` and `N` be models of `G` and `G'` away from `S` and `S'`, and let `e` be an isomorphism
of `G` with `G'` over `L`. There is a finite subset of `L` such that, for every `v` outside `S` and
`S'` and every embedding of `L` over `K` into `Breve K_v` which maps this subset to `𝒪[Breve K_v]`,
the isomorphism of `G(Breve K_v)` with `G'(Breve K_v)` given by `e` identifies the points of `M` with
values in `𝒪[Breve K_v]` with those of `N`. -/
theorem exists_finset_forall_map_brevePoints :
    ∃ t : Finset L, ∀ (v : HeightOneSpectrum R) (hv : v ∉ S) (hv' : v ∉ S')
      [Algebra L (Breve (v.adicCompletion K))] [IsScalarTower K L (Breve (v.adicCompletion K))],
      (∀ l ∈ t, algebraMap L (Breve (v.adicCompletion K)) l ∈ 𝒪[Breve (v.adicCompletion K)]) →
      (M.brevePoints v hv).map (e.formPointsMulEquiv (Breve (v.adicCompletion K))).toMonoidHom =
        N.brevePoints v hv' := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_forall_formPointsMulEquiv_mem_brevePoints M N e
  obtain ⟨t', ht'⟩ := exists_finset_forall_formPointsMulEquiv_mem_brevePoints N M e.symm
  refine ⟨t ∪ t', fun v hv hv' _ _ h ↦ le_antisymm ?_ fun y hy ↦ ?_⟩
  · rw [Subgroup.map_le_iff_le_comap]
    exact fun x hx ↦ ht v hv hv' (fun l hl ↦ h l (Finset.mem_union_left _ hl)) x hx
  · refine ⟨e.symm.formPointsMulEquiv _ y,
      ht' v hv' hv (fun l hl ↦ h l (Finset.mem_union_right _ hl)) y hy, ?_⟩
    rw [← e.formPointsMulEquiv_symm]
    exact (e.formPointsMulEquiv _).apply_symm_apply y

end BrevePoints

/-! ### The description at almost all places -/

/-- **Local and integral points of a form as fixed points of a twisted Frobenius.** Let `G` and `G'`
be affine groups over a number field `K`, with models `M` and `N` away from sets `S` and `S'` of
places, and let `e` be an isomorphism of `G` with `G'` over a finite Galois extension `L`. Suppose
that the cocycle of the form `G` of `G'` takes its values in automorphisms `γ σ` of `G'` over `K`,
that is, `e⁻¹ (1 ⊗ γ σ h) = σ (e⁻¹ (1 ⊗ h))`. Then for all but finitely many of the finite places
`v` of `K` outside `S` and `S'` there are a place `w` of `L` above `v`, an arithmetic Frobenius
element `σ` at `w`, an embedding `ι` of `L` into `Breve K_v` on which `φ` acts by `σ`, and an
isomorphism `Φ` of topological groups of `G(K_v)` with the group of fixed points of
`x ↦ φ ∘ x ∘ (γ σ)⁻¹` in `G'(Breve K_v)`. The isomorphism is `x ↦ x_L ∘ e⁻¹`, where `x_L` is the
`L`-linear extension of `x` along `ι`, and it carries the integral points of `M` onto the fixed
points in the integral points of `N`. -/
theorem eventually_map_localPoints_eq_fixedSubgroup_inf [NumberField K]
    {S S' : Set (HeightOneSpectrum (𝓞 K))} (M : SIntegerModel (𝓞 K) K H S)
    (N : SIntegerModel (𝓞 K) K H' S') {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (e : L ⊗[K] H ≃ₐc[L] L ⊗[K] H') {γ : (L ≃ₐ[K] L) → (H' ≃ₐc[K] H')}
    (hγ : ∀ σ h, e.symm (1 ⊗ₜ γ σ h) = σ • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (hv : v ∉ S) (hv' : v ∉ S'),
      ∃ (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) (ι : L →ₐ[K] Breve (v.adicCompletion K))
        (Φ : AdelicPoints.LocalPoints (𝓞 K) K H v ≃ₜ* fixedSubgroup ((γ σ).twistedFrobenius v)),
        w.asIdeal.LiesOver v.asIdeal ∧ IsArithFrobAt (𝓞 K) σ w.asIdeal ∧
          (∀ l, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι l) = ι (σ l)) ∧
          (∀ x h, (Φ x : WithConv (H' →ₐ[K] Breve (v.adicCompletion K))).ofConv h =
            Algebra.TensorProduct.lift ι ((IsScalarTower.toAlgHom K (v.adicCompletion K)
              (Breve (v.adicCompletion K))).comp x.ofConv) (fun _ _ ↦ .all _ _)
                (e.symm (1 ⊗ₜ h))) ∧
          (M.localPoints v hv).map ((fixedSubgroup _).subtype.comp Φ.toMonoidHom) =
            fixedSubgroup ((γ σ).twistedFrobenius v) ⊓ N.brevePoints v hv' := by
  obtain ⟨t, ht⟩ := exists_finset_forall_map_brevePoints M N e
  filter_upwards [t.eventually_forall_liesOver_valuation_le_one (A := 𝓞 K) (B := 𝓞 L),
    (TauCeti.NumberField.ramifiedSupport K L).finite_toSet.compl_mem_cofinite] with v hvt hvr hv hv'
  obtain ⟨ι, σ, hσ⟩ := exists_algHom_breve_of_notMem_ramifiedSupport (K := K) (L := L) (v := v) hvr
  obtain ⟨w, hw, hwι⟩ := ι.exists_heightOneSpectrum_isEquiv_comap_valuation_breve
  let _ : Algebra L (Breve (v.adicCompletion K)) := ι.toRingHom.toAlgebra
  -- The `L`-algebra structure of `Breve K_v` is defined from `ι`.
  have halg (l : L) : algebraMap L (Breve (v.adicCompletion K)) l = ι l := rfl
  have : IsScalarTower K L (Breve (v.adicCompletion K)) :=
    .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have : ContinuousConstSMul L (Breve (v.adicCompletion K)) :=
    ⟨fun l ↦ by simpa only [Algebra.smul_def] using continuous_const_mul _⟩
  let j := IsScalarTower.toAlgHom K (v.adicCompletion K) (Breve (v.adicCompletion K))
  have hφ (l : L) :
      ((MaxUnramifiedCompletion.frobenius (v.adicCompletion K)).restrictScalars K).toAlgHom
        (algebraMap L _ l) = algebraMap L _ (σ l) := by
    rw [halg, halg, ← hσ, AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply]
  -- `twistedFrobenius` is `twistedMapValue` of the Frobenius by definition.
  let Φ : AdelicPoints.LocalPoints (𝓞 K) K H v ≃ₜ* fixedSubgroup ((γ σ).twistedFrobenius v) :=
    e.fixedPointsContinuousMulEquiv (j := j) (hγ σ) hφ
      (MaxUnramifiedCompletion.isClosedEmbedding_algebraMap (v.adicCompletion K)).isEmbedding
      (fixedPoints_frobenius (v.adicCompletion K))
  have hΦ (x) : (Φ x : WithConv (H' →ₐ[K] Breve (v.adicCompletion K))) =
      e.formPointsMulEquiv _ (AlgHom.mapValue j x) :=
    (e.coe_fixedPointsContinuousMulEquiv _ _ _ _ x).trans (e.formPointsHom_apply j x)
  have hlift (x : AdelicPoints.LocalPoints (𝓞 K) K H v) (y : L ⊗[K] H) :
      (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue j x)).ofConv y =
        Algebra.TensorProduct.lift ι (j.comp x.ofConv) (fun _ _ ↦ .all _ _) y := by
    induction y using TensorProduct.inductionOn with
    | tmul l h => simp [Algebra.smul_def, halg]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have hbreve := ht v hv hv' fun l hl ↦ by
    rw [halg]
    exact hwι.le_one_iff_le_one.1 (hvt w hw l hl)
  refine ⟨w, σ, ι, Φ, hw, isArithFrobAt_of_frobenius_comp_eq hwι hσ, hσ, fun x h ↦ ?_, ?_⟩
  · rw [hΦ, BialgEquiv.formPointsMulEquiv_apply, hlift]
  rw [← hbreve]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(Φ x).property, AlgHom.mapValue j x, (M.mapValue_mem_brevePoints_iff hv).2 hx,
      (hΦ x).symm⟩
  · rintro ⟨hy, z, hz, rfl⟩
    obtain ⟨x, hx⟩ := Φ.surjective ⟨_, hy⟩
    have hxz : AlgHom.mapValue j x = z :=
      (e.formPointsMulEquiv _).injective ((hΦ x).symm.trans (congrArg Subtype.val hx))
    exact ⟨x, (M.mapValue_mem_brevePoints_iff hv).1 (hxz ▸ hz), congrArg Subtype.val hx⟩

end TauCeti.IntegralModel.SIntegerModel
