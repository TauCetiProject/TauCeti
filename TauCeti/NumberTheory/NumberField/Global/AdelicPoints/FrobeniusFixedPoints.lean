/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Points
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
public import TauCeti.RingTheory.DedekindDomain.SInteger.Breve
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Form
import TauCeti.FieldTheory.Galois.Restriction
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
places `v` outside `S` and `S'`, hence for almost all `v` if `S` and `S'` are finite, `L` embeds
into `Breve K_v`, and every embedding gives a Frobenius element `σ` at a place of `L` above `v` such
that `G(K_v)` is isomorphic to `{x ∈ G'(Breve K_v) | φ ∘ x = x ∘ γ σ}`, and the integral points
`𝓗(𝒪_v)` correspond to the points in this group which lie in `𝓗'(𝒪[Breve K_v])`. So the pair
`(G(K_v), 𝓗(𝒪_v))` is determined by `G'`, its integral model and the automorphism `γ σ`: it consists
of the fixed points of the twisted Frobenius `BialgEquiv.twistedFrobenius` on `G'(Breve K_v)` and on
`𝓗'(𝒪[Breve K_v])`.

Besides `S` and `S'`, the excluded places are those which ramify in `L` and those where the
isomorphism over `L` or its inverse has denominators with respect to the models. The models are
arbitrary: no smoothness or flatness is needed, since only the values of points on generators of the
coordinate algebras matter.

## Main definitions

* `TauCeti.IntegralModel.SIntegerModel.brevePoints`: the points of a model with values in
  `𝒪[Breve K_v]`, as a subgroup of `G(Breve K_v)`.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.toConv_comp_mem_brevePoints_iff`: a point of `G(K_v)` lies in
  `𝓗(𝒪_v)` exactly when its image in `G(Breve K_v)` lies in `𝓗(𝒪[Breve K_v])`.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_map_brevePoints`: an isomorphism over
  `L` identifies the points of the two models with values in `𝒪[Breve K_v]` as soon as finitely many
  elements of `L` are integral in `Breve K_v`.
* `eventually_exists_map_localPoints_eq_fixedSubgroup_inf_brevePoints`, in the same namespace:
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
`𝓗(𝒪[Breve K_v])`. The image is written in the form to which `simp` brings `AlgHom.mapValue`. -/
@[simp]
theorem toConv_comp_mem_brevePoints_iff {v : HeightOneSpectrum R} (hv : v ∉ S)
    {x : AdelicPoints.LocalPoints R K H v} :
    WithConv.toConv ((IsScalarTower.toAlgHom K (v.adicCompletion K)
      (Breve (v.adicCompletion K))).comp x.ofConv) ∈ M.brevePoints v hv ↔
        x ∈ M.localPoints v hv := by
  rw [mem_brevePoints_iff, mem_localPoints_iff]
  refine forall_congr' fun a ↦ ?_
  rw [WithConv.ofConv_toConv, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
  exact HeightOneSpectrum.algebraMap_mem_integer_breve_iff

variable {L : Type*} [CommSemiring L] [Algebra K L] (e : L ⊗[K] H ≃ₐc[L] L ⊗[K] H')

/-- Let `M` and `N` be models of `G` and `G'` away from `S` and `S'`, and let `e` be an isomorphism
of `G` with `G'` over `L`. There is a finite subset of `L` such that, for every `v` outside `S` and
`S'` and every embedding of `L` over `K` into `Breve K_v` which maps this subset to `𝒪[Breve K_v]`,
the isomorphism of `G(Breve K_v)` with `G'(Breve K_v)` given by `e` identifies the points of `M`
with values in `𝒪[Breve K_v]` with those of `N`. -/
theorem exists_finset_forall_map_brevePoints :
    ∃ t : Finset L, ∀ (v : HeightOneSpectrum R) (hv : v ∉ S) (hv' : v ∉ S')
      [Algebra L (Breve (v.adicCompletion K))] [IsScalarTower K L (Breve (v.adicCompletion K))],
      (∀ l ∈ t, algebraMap L (Breve (v.adicCompletion K)) l ∈ 𝒪[Breve (v.adicCompletion K)]) →
      (M.brevePoints v hv).map (e.formPointsMulEquiv (Breve (v.adicCompletion K))).toMonoidHom =
        N.brevePoints v hv' := by
  obtain ⟨t, ht⟩ := exists_finset_forall_map_mrange_pointsMap.{u} M.genericFiberEquiv
    N.genericFiberEquiv e
  refine ⟨t, fun v hv hv' _ _ h ↦ SetLike.coe_injective ?_⟩
  have := congrArg SetLike.coe <| ht (Breve (v.adicCompletion K)) (v.breveIntegersSubalgebra K hv)
    (v.breveIntegersSubalgebra K hv') (fun _ ↦ by simp) (by simpa using h)
  simpa [brevePoints] using this

end BrevePoints

/-! ### The description at almost all places -/

/-- **Local and integral points of a form as fixed points of a twisted Frobenius.** Let `G` and `G'`
be affine groups over a number field `K`, with models `M` and `N` away from sets `S` and `S'` of
places, and let `e` be an isomorphism of `G` with `G'` over a finite Galois extension `L`. Suppose
that the cocycle of the form `G` of `G'` takes its values in automorphisms `γ σ` of `G'` over `K`,
that is, `e⁻¹ (1 ⊗ γ σ h) = σ (e⁻¹ (1 ⊗ h))`. Then for all but finitely many of the finite places
`v` of `K` outside `S` and `S'` the field `L` embeds into `Breve K_v` over `K`, and for every
embedding `ι` there are a place `w` of `L` above `v`, an arithmetic Frobenius element `σ` at `w`
such that `φ` acts on `L` by `σ`, and an isomorphism `Φ` of topological groups of `G(K_v)` with the
group of fixed points of `x ↦ φ ∘ x ∘ (γ σ)⁻¹` in `G'(Breve K_v)`. The isomorphism is
`x ↦ x_L ∘ e⁻¹`, where `x_L` is the `L`-linear extension of `x` along `ι`, and it carries the
integral points of `M` onto the fixed points in the integral points of `N`. -/
theorem eventually_exists_map_localPoints_eq_fixedSubgroup_inf_brevePoints [NumberField K]
    {S S' : Set (HeightOneSpectrum (𝓞 K))} (M : SIntegerModel (𝓞 K) K H S)
    (N : SIntegerModel (𝓞 K) K H' S') {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (e : L ⊗[K] H ≃ₐc[L] L ⊗[K] H') {γ : (L ≃ₐ[K] L) → (H' ≃ₐc[K] H')}
    (hγ : ∀ σ h, e.symm (1 ⊗ₜ γ σ h) = σ • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (hv : v ∉ S) (hv' : v ∉ S'),
      Nonempty (L →ₐ[K] Breve (v.adicCompletion K)) ∧ ∀ ι : L →ₐ[K] Breve (v.adicCompletion K),
        ∃ (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L)
          (Φ : AdelicPoints.LocalPoints (𝓞 K) K H v ≃ₜ*
            fixedSubgroup ((γ σ).twistedFrobenius (v.adicCompletion K))),
          w.asIdeal.LiesOver v.asIdeal ∧ IsArithFrobAt (𝓞 K) σ w.asIdeal ∧
            (∀ l, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι l) = ι (σ l)) ∧
            (∀ x h, (Φ x : WithConv (H' →ₐ[K] Breve (v.adicCompletion K))).ofConv h =
              Algebra.TensorProduct.lift ι ((IsScalarTower.toAlgHom K (v.adicCompletion K)
                (Breve (v.adicCompletion K))).comp x.ofConv) (fun _ _ ↦ .all _ _)
                  (e.symm (1 ⊗ₜ h))) ∧
            (M.localPoints v hv).map ((fixedSubgroup _).subtype.comp Φ.toMonoidHom) =
              fixedSubgroup ((γ σ).twistedFrobenius (v.adicCompletion K)) ⊓
                N.brevePoints v hv' := by
  obtain ⟨t, ht⟩ := exists_finset_forall_map_brevePoints M N e
  filter_upwards [t.eventually_forall_liesOver_valuation_le_one (A := 𝓞 K) (B := 𝓞 L),
    (TauCeti.NumberField.ramifiedSupport K L).finite_toSet.compl_mem_cofinite] with v hvt hvr hv hv'
  refine ⟨nonempty_algHom_breve_of_notMem_ramifiedSupport hvr, fun ι ↦ ?_⟩
  let σ := ι.restrictNormalHom
    ((MaxUnramifiedCompletion.frobenius (v.adicCompletion K)).restrictScalars K)
  have hσ (l : L) : MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι l) = ι (σ l) := by
    simp only [σ, AlgHom.restrictNormalHom_commutes, AlgEquiv.restrictScalars_apply]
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
  -- On elements, `j` is `algebraMap` and the restricted Frobenius is the Frobenius, by definition.
  let Φ := e.fixedPointsContinuousMulEquiv (j := j) (hγ σ) hφ
    (MaxUnramifiedCompletion.isClosedEmbedding_algebraMap (v.adicCompletion K)).isEmbedding
    (fixedPoints_frobenius (v.adicCompletion K))
  have hΦ (x) : (Φ x : WithConv (H' →ₐ[K] Breve (v.adicCompletion K))) =
      e.formPointsMulEquiv _ (AlgHom.mapValue j x) :=
    (e.coe_fixedPointsContinuousMulEquiv _ _ _ _ x).trans (e.formPointsHom_apply j x)
  have hbreve := ht v hv hv' fun l hl ↦ by
    rw [halg, apply_mem_integer_breve_iff_of_isEquiv_comap hwι]
    exact hvt w hw l hl
  refine ⟨w, σ, ?_⟩
  rw [BialgEquiv.twistedFrobenius_def]
  refine ⟨Φ, hw, isArithFrobAt_of_frobenius_comp_eq hwι hσ, hσ, fun x h ↦ ?_, ?_⟩
  · have hι : IsScalarTower.toAlgHom K L (Breve (v.adicCompletion K)) = ι := AlgHom.ext halg
    rw [hΦ, BialgEquiv.formPointsMulEquiv_apply_eq_lift]
    simp only [hι, AlgHom.mapValue_apply, WithConv.ofConv_toConv, j]
  rw [← hbreve]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(Φ x).property, AlgHom.mapValue j x, by simpa [j] using hx, (hΦ x).symm⟩
  · rintro ⟨hy, z, hz, rfl⟩
    obtain ⟨x, hx⟩ := Φ.surjective ⟨_, hy⟩
    have hxz : AlgHom.mapValue j x = z :=
      (e.formPointsMulEquiv _).injective ((hΦ x).symm.trans (congrArg Subtype.val hx))
    exact ⟨x, by simpa [← hxz, j] using hz, congrArg Subtype.val hx⟩

end TauCeti.IntegralModel.SIntegerModel
