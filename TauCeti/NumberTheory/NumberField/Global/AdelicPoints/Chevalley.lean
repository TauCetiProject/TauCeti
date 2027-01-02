/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Graph.Comorphism
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominant
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.FrobeniusFixedPoints
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.LocalField.Unramified.Cartan
import TauCeti.Topology.Algebra.Group.FixedSubgroup

/-!
# Quasi-split forms of Chevalley groups at almost all places

Let `𝒢` be the simply connected Chevalley group scheme over `ℤ` of Dynkin type `t`. Let `G` be an
affine group over a number field `K` which becomes isomorphic to `𝒢` over a finite Galois extension
`L` of `K`, and suppose that the cocycle of the form `G` of `𝒢` takes its values in the graph
automorphisms `γ_σ` of `𝒢`, for symmetries `σ` of the Dynkin diagram of `t`. Such a `G` is
quasi-split, and every simply connected, absolutely simple, quasi-split group over `K` of type `t`
which splits over `L` has this form for a suitable isomorphism over `L`: the Galois group acts on a
pinned split group through automorphisms of the pinning. The results are stated for the cocycle, and
this description is not used.

Let `𝓗` be an integral model of `G`. This file shows that for almost all finite places `v` of `K`
the pair `(G(K_v), 𝓗(𝒪_v))` is the unramified group with its hyperspecial subgroup that
`TauCeti.NumberTheory.LocalField.Unramified.Cartan` studies. With `σ` the symmetry attached to a
Frobenius element at `v`, `φ` the Frobenius of the completed maximal unramified extension
`Breve K_v` and `F = γ_σ ∘ 𝒢(φ)`, it is the pair `(𝒢(Breve K_v)^F, 𝒢(𝒪[Breve K_v])^F)`. So at almost
all places the Cartan decomposition holds, with the points of `G(K_v)` that correspond to the torus
points `T(π^l)` as representatives, for a uniformizer `π` of `K_v` and the dominant cocharacters `l`
invariant under `σ`, and the Hecke algebra of `(G(K_v), 𝓗(𝒪_v))` is commutative.

The excluded places depend on the model and on the isomorphism over `L`, but not on the ring of
coefficients of the Hecke algebra.

## Main definitions

* `TauCeti.IntegralModel.SIntegerModel.chevalley`: the Chevalley group scheme of a Chevalley datum
  as an integral model of its base change to the fraction field of a Dedekind domain.

## Main results

All in the namespace `TauCeti.IntegralModel.SIntegerModel`.

* `baseChangePointsMulEquiv_mem_localPoints_chevalley_iff`,
  `baseChangePointsMulEquiv_mem_brevePoints_chevalley_iff`: the integral points of this model are
  the matrix points over `𝒪_v` and over `𝒪[Breve K_v]`.
* `eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut`: the description of
  `(G(K_v), 𝓗(𝒪_v))` as the fixed points of `F`, for almost all `v`.
* `eventually_exists_existsUnique_mem_doubleCoset_localPoints`: the Cartan decomposition for almost
  all `v`.
* `eventually_isMulCommutative_heckeFunctionAlgebra_level`: the Hecke algebra is commutative for
  almost all `v`.

## References

* J. Tits, *Reductive groups over local fields*, in: Automorphic forms, representations and
  `L`-functions, Proc. Sympos. Pure Math. 33 (1979), Part 1, §1.10, §3.3 and §3.8.
* A. Borel, *Automorphic L-functions*, in the same volume, Part 2, §§6–7 and §10.
-/

public section

open Filter IsDedekindDomain NumberField ValuativeRel TauCeti.MaxUnramifiedCompletion
open scoped TensorProduct

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

namespace TauCeti

namespace IntegralModel.SIntegerModel

universe u

/-! ### The Chevalley group scheme as an integral model -/

section Model

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R)) {t : DynkinType} {ht : t.Valid}
  (D : t.ChevalleyDatum ht)

/-- **The Chevalley model.** The base change to the `S`-integers of the Chevalley group scheme of a
Chevalley datum, as an integral model of the base change to `K`. -/
-- The coordinate algebra must compute: statements about the model use its elements `s ⊗ h`.
@[expose] noncomputable def chevalley :
    SIntegerModel R K (K ⊗[ℤ] D.coordinateHopfAlgebra) S where
  coord := CommHopfAlgCat.of (S.integer K) (S.integer K ⊗[ℤ] D.coordinateHopfAlgebra)
  finitePresentation :=
    have : Algebra.FinitePresentation ℤ D.coordinateHopfAlgebra :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    inferInstanceAs <| Algebra.FinitePresentation (S.integer K)
      (S.integer K ⊗[ℤ] D.coordinateHopfAlgebra)
  genericFiberEquiv := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv ℤ (S.integer K) _ K

/-- The coordinate algebra of the Chevalley model is the base change to the `S`-integers of the
coordinate algebra of the Chevalley group scheme. -/
@[simp]
theorem chevalley_coord :
    (chevalley R K S D).coord =
      CommHopfAlgCat.of (S.integer K) (S.integer K ⊗[ℤ] D.coordinateHopfAlgebra) :=
  (rfl)

/-- The identification of the generic fibre of the Chevalley model multiplies the scalars. -/
@[simp↓]
theorem chevalley_genericFiberEquiv_tmul (a : K) (s : S.integer K) (h : D.coordinateHopfAlgebra) :
    (chevalley R K S D).genericFiberEquiv (a ⊗ₜ (s ⊗ₜ[ℤ] h)) = (s • a) ⊗ₜ h :=
  Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul ℤ (S.integer K) _ K a s h

/-- The coordinate functions of the integral group scheme generate the coordinate algebra of the
Chevalley model. -/
private theorem adjoin_image_chevalley_coord_eq_top :
    Algebra.adjoin (S.integer K) (A := (chevalley R K S D).coord)
      ((fun h : D.coordinateHopfAlgebra ↦ (1 : S.integer K) ⊗ₜ[ℤ] h) '' Set.univ) = ⊤ :=
  Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ _ _)

variable {R K S D}

/-- A condition on the generators of the coordinate algebra of the Chevalley model is a condition on
the coordinate functions of the integral group scheme. -/
private theorem forall_mem_image_chevalley_iff {P : K ⊗[ℤ] D.coordinateHopfAlgebra → Prop} :
    (∀ a ∈ (fun h : D.coordinateHopfAlgebra ↦ (1 : S.integer K) ⊗ₜ[ℤ] h) '' Set.univ,
      P ((chevalley R K S D).genericFiberEquiv (1 ⊗ₜ a))) ↔ ∀ h, P (1 ⊗ₜ h) := by
  have h (a) : (chevalley R K S D).genericFiberEquiv (1 ⊗ₜ ((1 : S.integer K) ⊗ₜ[ℤ] a)) = 1 ⊗ₜ a := by
    rw [chevalley_genericFiberEquiv_tmul, one_smul]
  refine ⟨fun hP a ↦ h a ▸ hP _ ⟨a, trivial, rfl⟩, ?_⟩
  rintro hP _ ⟨a, -, rfl⟩
  exact (h a).symm ▸ hP a

/-- The integral points of the Chevalley model at a place `v ∉ S` are the matrix points over
`𝒪_v`. -/
theorem baseChangePointsMulEquiv_mem_localPoints_chevalley_iff {v : HeightOneSpectrum R}
    (hv : v ∉ S) {g : D.points (v.adicCompletion K)} :
    D.baseChangePointsMulEquiv K (v.adicCompletion K) g ∈ (chevalley R K S D).localPoints v hv ↔
      g ∈ ((D.pointsPresentation (v.adicCompletionIntegers K)).map
        (D.pointsPresentation (v.adicCompletion K))
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).range := by
  rw [mem_localPoints_iff_of_adjoin_eq_top _ v hv (adjoin_image_chevalley_coord_eq_top R K S D),
    D.mem_range_map_iff_forall_baseChangePointsMulEquiv (K := K) Subtype.val_injective]
  refine (forall_mem_image_chevalley_iff (P := fun a ↦ (D.baseChangePointsMulEquiv K
    (v.adicCompletion K) g).ofConv a ∈ v.adicCompletionIntegers K)).trans (forall_congr' fun h ↦ ?_)
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩

/-- The points of the Chevalley model with values in `𝒪[Breve K_v]`, at a place `v ∉ S`, are the
matrix points over `𝒪[Breve K_v]`. -/
theorem baseChangePointsMulEquiv_mem_brevePoints_chevalley_iff [Ring.HasFiniteQuotients R]
    {v : HeightOneSpectrum R} (hv : v ∉ S) {g : D.points (Breve (v.adicCompletion K))} :
    D.baseChangePointsMulEquiv K (Breve (v.adicCompletion K)) g ∈
        (chevalley R K S D).brevePoints v hv ↔
      g ∈ ((D.pointsPresentation 𝒪[Breve (v.adicCompletion K)]).map
        (D.pointsPresentation (Breve (v.adicCompletion K)))
          (algebraMap 𝒪[Breve (v.adicCompletion K)] (Breve (v.adicCompletion K)))).range := by
  rw [mem_brevePoints_iff_of_adjoin_eq_top _ hv (adjoin_image_chevalley_coord_eq_top R K S D),
    D.mem_range_map_iff_forall_baseChangePointsMulEquiv (K := K) Subtype.val_injective]
  refine (forall_mem_image_chevalley_iff (P := fun a ↦ (D.baseChangePointsMulEquiv K
    (Breve (v.adicCompletion K)) g).ofConv a ∈ 𝒪[Breve (v.adicCompletion K)])).trans
      (forall_congr' fun h ↦ ?_)
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩

end Model

/-! ### Forms of a Chevalley group at almost all places -/

section Form

variable {K : Type u} [Field K] [NumberField K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum (𝓞 K))} (M : SIntegerModel (𝓞 K) K H S)
  {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {t : DynkinType} (ht : t.Valid)
  (e : L ⊗[K] H ≃ₐc[L] L ⊗[K] (K ⊗[ℤ] (t.scChevalleyDatum ht).coordinateHopfAlgebra))
  {c : (L ≃ₐ[K] L) → t.diagramSymmetry}

/-- The Frobenius `γ_σ ∘ 𝒢(φ)` on the points over `A`, for `σ` with `hσ : σ ∈ t.diagramSymmetry`. -/
local notation "Φ[" hσ ", " A ", " φ "]" => MonoidHom.comp
  (MulEquiv.toMonoidHom (DynkinType.chevalleyGraphAut ht hσ A))
  (GeneralLinear.IntegralPointsPresentation.map
    (DynkinType.ChevalleyDatum.pointsPresentation (DynkinType.scChevalleyDatum t ht) A)
    (DynkinType.ChevalleyDatum.pointsPresentation (DynkinType.scChevalleyDatum t ht) A)
    (RingHomClass.toRingHom φ))

/-- The map `𝒢(𝒪[Breve E]) → 𝒢(Breve E)`. -/
local notation "ι[" E "]" => GeneralLinear.IntegralPointsPresentation.map
  (DynkinType.ChevalleyDatum.pointsPresentation (DynkinType.scChevalleyDatum t ht) 𝒪[Breve E])
  (DynkinType.ChevalleyDatum.pointsPresentation (DynkinType.scChevalleyDatum t ht) (Breve E))
  (algebraMap 𝒪[Breve E] (Breve E))

/-- The matrix points and the points of the base change of `𝒢` are identified so that `γ_σ ∘ 𝒢(φ)`
becomes the twisted Frobenius. -/
private theorem baseChangePointsContinuousMulEquiv_comp_eq_twistedFrobenius_comp
    (v : HeightOneSpectrum (𝓞 K)) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) :
    (((t.scChevalleyDatum ht).baseChangePointsContinuousMulEquiv K
      (Breve (v.adicCompletion K))).toMulEquiv : _ →* _).comp
        Φ[hσ, Breve (v.adicCompletion K),
          MaxUnramifiedCompletion.frobenius (v.adicCompletion K)] =
      ((t.chevalleyGraphBialgEquiv ht hσ K).twistedFrobenius (v.adicCompletion K)).comp
        (((t.scChevalleyDatum ht).baseChangePointsContinuousMulEquiv K
          (Breve (v.adicCompletion K))).toMulEquiv : _ →* _) := by
  have hφ : (((MaxUnramifiedCompletion.frobenius (v.adicCompletion K)).restrictScalars K).toAlgHom :
      Breve (v.adicCompletion K) →+* Breve (v.adicCompletion K)) =
        RingHomClass.toRingHom (MaxUnramifiedCompletion.frobenius (v.adicCompletion K)) :=
    RingHom.ext fun x ↦ AlgEquiv.restrictScalars_apply K _ x
  refine MonoidHom.ext fun g ↦ ?_
  have h := t.twistedMapValue_chevalleyGraphBialgEquiv ht hσ
    ((MaxUnramifiedCompletion.frobenius (v.adicCompletion K)).restrictScalars K).toAlgHom g
  rw [hφ, ← DynkinType.ChevalleyDatum.baseChangePointsContinuousMulEquiv_apply,
    ← DynkinType.ChevalleyDatum.baseChangePointsContinuousMulEquiv_apply,
    ← BialgEquiv.twistedFrobenius_def] at h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact h.symm

/-- The fixed points of `γ_σ ∘ 𝒢(φ)` in `𝒢(𝒪[Breve K_v])` are the fixed points in `𝒢(Breve K_v)`
which are integral for the Chevalley model. -/
private theorem map_fixedSubgroup_eq_inf_comap_brevePoints_chevalley {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) :
    (fixedSubgroup Φ[hσ, 𝒪[Breve (v.adicCompletion K)],
      integerFrobenius (v.adicCompletion K)]).map ι[v.adicCompletion K] =
      fixedSubgroup Φ[hσ, Breve (v.adicCompletion K),
        MaxUnramifiedCompletion.frobenius (v.adicCompletion K)] ⊓
        ((chevalley (𝓞 K) K S (t.scChevalleyDatum ht)).brevePoints v hv).comap
          (((t.scChevalleyDatum ht).baseChangePointsContinuousMulEquiv K
            (Breve (v.adicCompletion K))).toMulEquiv : _ →* _) := by
  rw [t.map_fixedSubgroup_chevalleyGraphAut_comp_map_integerFrobenius ht, inf_comm]
  refine congrArg _ (Subgroup.ext fun g ↦ Iff.symm <| Iff.trans ?_
    (baseChangePointsMulEquiv_mem_brevePoints_chevalley_iff hv))
  rw [← DynkinType.ChevalleyDatum.baseChangePointsContinuousMulEquiv_apply]
  exact Subgroup.mem_comap

/-- **Forms of a Chevalley group by graph automorphisms are unramified at almost all places.** Let
`G` be a form over a number field `K` of the simply connected Chevalley group `𝒢` of type `t`, split
by an isomorphism `e` over a finite Galois extension `L`, whose cocycle takes its values in the
graph automorphisms `γ_(c s)`, and let `M` be an integral model of `G` away from `S`. For almost all
finite places `v ∉ S` of `K` the field `L` embeds into `Breve K_v` over `K`, and for every embedding
`j` there are a place `w` of `L` above `v`, an arithmetic Frobenius element `s` at `w` such that the
Frobenius `φ` of `Breve K_v` acts on `L` by `s`, and an isomorphism `Ψ` of topological groups of
`G(K_v)` with the fixed points of `F = γ_(c s) ∘ 𝒢(φ)` in `𝒢(Breve K_v)`. The isomorphism is
`x ↦ x_L ∘ e⁻¹`, where `x_L` is the `L`-linear extension of `x` along `j`, and it carries the
integral points of `M` onto the fixed points of `F` in `𝒢(𝒪[Breve K_v])`. -/
theorem eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut
    (hc : ∀ s h, e.symm (1 ⊗ₜ t.chevalleyGraphBialgEquiv ht (c s).property K h) =
      s • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ hv : v ∉ S,
      Nonempty (L →ₐ[K] Breve (v.adicCompletion K)) ∧ ∀ j : L →ₐ[K] Breve (v.adicCompletion K),
        ∃ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[K] L)
          (Ψ : AdelicPoints.LocalPoints (𝓞 K) K H v ≃ₜ* fixedSubgroup
            Φ[(c s).property, Breve (v.adicCompletion K),
              MaxUnramifiedCompletion.frobenius (v.adicCompletion K)]),
          w.asIdeal.LiesOver v.asIdeal ∧ IsArithFrobAt (𝓞 K) s w.asIdeal ∧
            (∀ l, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (j l) = j (s l)) ∧
            (∀ x h, ((t.scChevalleyDatum ht).baseChangePointsMulEquiv K _ (Ψ x)).ofConv h =
              Algebra.TensorProduct.lift j ((IsScalarTower.toAlgHom K (v.adicCompletion K)
                (Breve (v.adicCompletion K))).comp x.ofConv) (fun _ _ ↦ .all _ _)
                  (e.symm (1 ⊗ₜ h))) ∧
            (M.localPoints v hv).map ((fixedSubgroup _).subtype.comp Ψ.toMonoidHom) =
              (fixedSubgroup Φ[(c s).property, 𝒪[Breve (v.adicCompletion K)],
                integerFrobenius (v.adicCompletion K)]).map ι[v.adicCompletion K] := by
  refine (eventually_exists_map_localPoints_eq_fixedSubgroup_inf_brevePoints M
    (chevalley (𝓞 K) K ∅ (t.scChevalleyDatum ht)) e hc).mono fun v h hv ↦ ?_
  obtain ⟨hL, h⟩ := h hv (Set.notMem_empty v)
  refine ⟨hL, fun j ↦ ?_⟩
  obtain ⟨w, s, Φ, hw, hs, hj, hΦ, hΦM⟩ := h j
  -- The groups `G'` and `Q` are given explicitly: unification does not find their group structures.
  let G' := (t.scChevalleyDatum ht).points (Breve (v.adicCompletion K))
  let Q := WithConv (K ⊗[ℤ] (t.scChevalleyDatum ht).coordinateHopfAlgebra →ₐ[K]
    Breve (v.adicCompletion K))
  let q : G' ≃ₜ* Q := (t.scChevalleyDatum ht).baseChangePointsContinuousMulEquiv K _
  have hq := baseChangePointsContinuousMulEquiv_comp_eq_twistedFrobenius_comp ht v (c s).property
  let r := ContinuousMulEquiv.fixedSubgroupCongr (G := G') (H := Q) q hq
  have hr := ContinuousMulEquiv.apply_coe_fixedSubgroupCongr_symm_apply (G := G') (H := Q) q hq
  have hU := ContinuousMulEquiv.map_trans_fixedSubgroupCongr_symm_eq (G := G') (H := Q) q hq Φ hΦM
  have hι := map_fixedSubgroup_eq_inf_comap_brevePoints_chevalley ht (Set.notMem_empty v)
    (c s).property
  refine ⟨w, s, Φ.trans r.symm, hw, hs, hj, fun x h ↦ ?_, hU.trans hι.symm⟩
  rw [← DynkinType.ChevalleyDatum.baseChangePointsContinuousMulEquiv_apply,
    ContinuousMulEquiv.trans_apply]
  exact (congrArg (fun y ↦ y.ofConv h) (hr (Φ x))).trans (hΦ x h)

/-- **The Cartan decomposition at almost all places of a form of a Chevalley group by graph
automorphisms.** For almost all finite places `v ∉ S` of `K` and every embedding `j` of `L` into
`Breve K_v`, let `w`, `s` and the isomorphism `Ψ` of `G(K_v)` with the fixed points of
`F = γ_(c s) ∘ 𝒢(φ)` in `𝒢(Breve K_v)` be as in
`eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut`. Let `π` be the image in
`Breve K_v` of a uniformizer of `K_v`. For each dominant cocharacter `l` of the torus of `𝒢` which is
invariant under the symmetry `c s` of the Dynkin diagram, the torus point `T(π^l)` is the image
under `Ψ` of a point `θ l` of `G(K_v)`, and every point of `G(K_v)` lies in the double coset
`𝓗(𝒪_v) (θ l) 𝓗(𝒪_v)` of exactly one such `l`. -/
theorem eventually_exists_existsUnique_mem_doubleCoset_localPoints
    (hc : ∀ s h, e.symm (1 ⊗ₜ t.chevalleyGraphBialgEquiv ht (c s).property K h) =
      s • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ hv : v ∉ S,
      Nonempty (L →ₐ[K] Breve (v.adicCompletion K)) ∧ ∀ j : L →ₐ[K] Breve (v.adicCompletion K),
        ∃ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[K] L)
          (Ψ : AdelicPoints.LocalPoints (𝓞 K) K H v ≃ₜ* fixedSubgroup
            Φ[(c s).property, Breve (v.adicCompletion K),
              MaxUnramifiedCompletion.frobenius (v.adicCompletion K)]),
          w.asIdeal.LiesOver v.asIdeal ∧ IsArithFrobAt (𝓞 K) s w.asIdeal ∧
            (∀ l, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (j l) = j (s l)) ∧
            (∀ x h, ((t.scChevalleyDatum ht).baseChangePointsMulEquiv K _ (Ψ x)).ofConv h =
              Algebra.TensorProduct.lift j ((IsScalarTower.toAlgHom K (v.adicCompletion K)
                (Breve (v.adicCompletion K))).comp x.ofConv) (fun _ _ ↦ .all _ _)
                  (e.symm (1 ⊗ₜ h))) ∧
            (M.localPoints v hv).map ((fixedSubgroup _).subtype.comp Ψ.toMonoidHom) =
              (fixedSubgroup Φ[(c s).property, 𝒪[Breve (v.adicCompletion K)],
                integerFrobenius (v.adicCompletion K)]).map ι[v.adicCompletion K] ∧
            ∀ (p : 𝒪[v.adicCompletion K]) (π : (Breve (v.adicCompletion K))ˣ), Irreducible p →
              (π : Breve (v.adicCompletion K)) =
                algebraMap (v.adicCompletion K) (Breve (v.adicCompletion K)) p →
              ∃ θ : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧
                  ∀ i, l ((c s : Equiv.Perm (Fin t.rank)) i) = l i} →
                    AdelicPoints.LocalPoints (𝓞 K) K H v,
                (∀ l, (Ψ (θ l) : (t.scChevalleyDatum ht).points (Breve (v.adicCompletion K))) =
                  (t.scChevalleyDatum ht).torusPoints _ fun i ↦ π ^ (l : Fin t.rank → ℤ) i) ∧
                ∀ g, ∃! l, g ∈ DoubleCoset.doubleCoset (θ l)
                  (M.localPoints v hv : Set (AdelicPoints.LocalPoints (𝓞 K) K H v))
                  (M.localPoints v hv) := by
  refine (M.eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut ht e
    hc).mono fun v h hv ↦ ?_
  refine ⟨(h hv).1, fun j ↦ ?_⟩
  obtain ⟨w, s, Ψ, hw, hs, hj, hΨj, hΨ⟩ := (h hv).2 j
  refine ⟨w, s, Ψ, hw, hs, hj, hΨj, hΨ, fun p π hp hπ ↦ ?_⟩
  let f := (fixedSubgroup _).subtype.comp Ψ.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp Ψ.injective
  let θ (l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧
      ∀ i, l ((c s : Equiv.Perm (Fin t.rank)) i) = l i}) :=
    Ψ.symm ⟨_, (t.chevalleyGraphAut_map_frobenius_torusPoints_zpow_eq_iff ht (c s).property hp hπ
      l).mpr l.property.2⟩
  have hθ (l) : (Ψ (θ l) : (t.scChevalleyDatum ht).points _) =
      (t.scChevalleyDatum ht).torusPoints _ fun i ↦ π ^ (l : Fin t.rank → ℤ) i := by
    rw [Ψ.apply_symm_apply]
  refine ⟨θ, hθ, fun g ↦ (existsUnique_congr fun l ↦ ?_).mp
    (t.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_frobenius_eq ht
      (c s).property hp hπ (Ψ g).property)⟩
  rw [← hΨ, ← hθ]
  exact DoubleCoset.map_mem_doubleCoset_map_iff (φ := f) ((f.ker_eq_bot_iff.mpr hf).trans_le bot_le)

/-- **The Hecke algebra of a form of a Chevalley group by graph automorphisms is commutative at
almost all places.** Let `G` be a form over a number field `K` of the simply connected Chevalley group `𝒢` of type `t`, split over a
finite Galois extension `L`, whose cocycle takes its values in the graph automorphisms of `𝒢`, and
let `M` be an integral model of `G` away from `S`. For almost all finite places `v` of `K`, the
Hecke algebra of `(G(K_v), M.level v)` is commutative, for every commutative semiring of
coefficients. -/
theorem eventually_isMulCommutative_heckeFunctionAlgebra_level
    (hc : ∀ s h, e.symm (1 ⊗ₜ t.chevalleyGraphBialgEquiv ht (c s).property K h) =
      s • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (A : Type*) [CommSemiring A],
      IsMulCommutative ((M.level v).HeckeFunctionAlgebra A) := by
  refine (M.eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut ht e
    hc).mono fun v h A _ ↦ ?_
  by_cases hv : v ∈ S
  -- At a place of `S` the level is the whole group, and the identity satisfies Gelfand's condition.
  · refine ⟨⟨Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset (.refl _) fun g ↦ ?_⟩⟩
    rw [M.level_of_mem hv]
    exact ⟨g⁻¹ * g⁻¹, trivial, 1, trivial, by simp⟩
  obtain ⟨⟨j⟩, h⟩ := h hv
  obtain ⟨w, s, Ψ, -, -, -, -, hΨ⟩ := h j
  rw [M.level_of_notMem hv]
  let E := v.adicCompletion K
  let f := (fixedSubgroup _).subtype.comp Ψ.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp Ψ.injective
  -- Transport the Chevalley involution of the fixed points to `G(K_v)`.
  let τ := (t.scChevalleyDatum ht).chevalleyInvolution (Breve E)
  have hτ : (τ : _ →* _).comp Φ[(c s).property, Breve E, MaxUnramifiedCompletion.frobenius E] =
      Φ[(c s).property, Breve E, MaxUnramifiedCompletion.frobenius E].comp τ :=
    MonoidHom.ext (t.chevalleyInvolution_chevalleyGraphAut_comp_map ht _ _)
  let θ := (Ψ.toMulEquiv.trans (fixedSubgroupCongr τ hτ)).trans Ψ.symm.toMulEquiv
  have hθ (g) : f (θ g) = τ (f g) := by
    simp only [f, θ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.trans_apply]
    exact (congrArg Subtype.val (Ψ.apply_symm_apply _)).trans
      (coe_fixedSubgroupCongr_apply τ hτ (Ψ g))
  refine ⟨⟨Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset θ fun g ↦ ?_⟩⟩
  obtain ⟨a, ha, b, hb, h⟩ :=
    t.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_frobenius_eq ht
      (c s).property (g := f g) (Ψ g).property
  rw [← hΨ] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a, ha, b, hb, hf (by rw [hθ, map_inv, h, map_mul, map_mul])⟩

end Form

end IntegralModel.SIntegerModel

end TauCeti
