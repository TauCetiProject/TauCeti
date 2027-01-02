/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.GraphComorphism
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominant
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.FrobeniusFixedPoints
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.LocalField.Unramified.Cartan
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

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

/-- Let `q : P → Q` be an isomorphism of topological groups that intertwines `F` and `F'`. An
isomorphism `Φ` of `G` with the fixed points of `F'` gives an isomorphism of `G` with the fixed
points of `F`, and a subgroup which `Φ` identifies with the fixed points in `V` is identified with
the fixed points in the preimage of `V`. -/
private theorem exists_map_eq_fixedSubgroup_inf_comap {G P Q : Type*} [Group G]
    [TopologicalSpace G] [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    (q : P ≃ₜ* Q) {F : P →* P} {F' : Q →* Q} (hF : ∀ g, F' (q g) = q (F g))
    (Φ : G ≃ₜ* fixedSubgroup F') {U : Subgroup G} {V : Subgroup Q}
    (hU : U.map ((fixedSubgroup F').subtype.comp Φ.toMonoidHom) = fixedSubgroup F' ⊓ V) :
    ∃ Ψ : G ≃ₜ* fixedSubgroup F,
      U.map ((fixedSubgroup F).subtype.comp Ψ.toMonoidHom) =
        fixedSubgroup F ⊓ V.comap q.toMulEquiv.toMonoidHom := by
  let r := q.ofSubgroups (fixedSubgroup F) (fixedSubgroup F') <|
    map_fixedSubgroup_eq q.toMulEquiv (MonoidHom.ext fun g ↦ (hF g).symm)
  refine ⟨Φ.trans r.symm, ?_⟩
  ext x
  have hr (y) : q (r.symm y : P) = y :=
    (congrArg q (q.coe_ofSubgroups_symm_apply _ y)).trans (q.apply_symm_apply _)
  have hx : q x ∈ fixedSubgroup F' ↔ x ∈ fixedSubgroup F := by
    rw [mem_fixedSubgroup, mem_fixedSubgroup, hF, q.injective.eq_iff]
  have hxU : x ∈ fixedSubgroup F ⊓ V.comap q.toMulEquiv.toMonoidHom ↔ q x ∈ fixedSubgroup F' ⊓ V :=
    and_congr_left' hx.symm
  rw [hxU, ← hU, Subgroup.mem_map, Subgroup.mem_map]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [← q.injective.eq_iff]
  exact Eq.congr_left (hr (Φ y))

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

/-- The identification of the generic fibre of the Chevalley model sends `1 ⊗ (1 ⊗ h)` to
`1 ⊗ h`. -/
theorem chevalley_genericFiberEquiv_one_tmul_one_tmul (h : D.coordinateHopfAlgebra) :
    (chevalley R K S D).genericFiberEquiv (1 ⊗ₜ ((1 : S.integer K) ⊗ₜ[ℤ] h)) = 1 ⊗ₜ h :=
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul ℤ (S.integer K) _ K 1 1 h).trans <| by
    rw [one_smul]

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
      P ((chevalley R K S D).genericFiberEquiv (1 ⊗ₜ a))) ↔ ∀ h, P (1 ⊗ₜ h) :=
  ⟨fun h a ↦ chevalley_genericFiberEquiv_one_tmul_one_tmul R K S D a ▸ h _ ⟨a, trivial, rfl⟩,
    fun h _ ⟨a, _, ha⟩ ↦
      ha ▸ (chevalley_genericFiberEquiv_one_tmul_one_tmul R K S D a).symm ▸ h a⟩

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

/-- **Quasi-split groups are unramified at almost all places.** Let `G` be a form over a number
field `K` of the simply connected Chevalley group `𝒢` of type `t`, split by an isomorphism `e` over
a finite Galois extension `L`, whose cocycle takes its values in the graph automorphisms `γ_(c s)`,
and let `M` be an integral model of `G` away from `S`. For almost all finite places `v ∉ S` of `K`
there are a place `w` of `L` above `v`, an arithmetic Frobenius element `s` at `w`, and an
isomorphism of topological groups of `G(K_v)` with the fixed points of `F = γ_(c s) ∘ 𝒢(φ)` in
`𝒢(Breve K_v)`, where `φ` is the Frobenius of `Breve K_v`, that carries the integral points of `M`
onto the fixed points of `F` in `𝒢(𝒪[Breve K_v])`. -/
theorem eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut
    (hc : ∀ s h, e.symm (1 ⊗ₜ t.chevalleyGraphBialgEquiv ht (c s).property K h) =
      s • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ hv : v ∉ S,
      ∃ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[K] L)
        (Ψ : AdelicPoints.LocalPoints (𝓞 K) K H v ≃ₜ* fixedSubgroup
          Φ[(c s).property, Breve (v.adicCompletion K),
            MaxUnramifiedCompletion.frobenius (v.adicCompletion K)]),
        w.asIdeal.LiesOver v.asIdeal ∧ IsArithFrobAt (𝓞 K) s w.asIdeal ∧
          (M.localPoints v hv).map ((fixedSubgroup _).subtype.comp Ψ.toMonoidHom) =
            (fixedSubgroup Φ[(c s).property, 𝒪[Breve (v.adicCompletion K)],
              integerFrobenius (v.adicCompletion K)]).map ι[v.adicCompletion K] := by
  filter_upwards [eventually_exists_map_localPoints_eq_fixedSubgroup_inf_brevePoints M
    (chevalley (𝓞 K) K ∅ (t.scChevalleyDatum ht)) e hc] with v h hv
  obtain ⟨⟨j⟩, hj⟩ := h hv (Set.notMem_empty v)
  obtain ⟨w, s, Φ, hw, hs, -, -, hΦ⟩ := hj j
  let E := v.adicCompletion K
  let D := t.scChevalleyDatum ht
  let q := D.baseChangePointsContinuousMulEquiv K (Breve E)
  have hq (g) : q g = D.baseChangePointsMulEquiv K (Breve E) g :=
    D.baseChangePointsContinuousMulEquiv_apply g
  have hF (g) : (t.chevalleyGraphBialgEquiv ht (c s).property K).twistedFrobenius E (q g) =
      q (Φ[(c s).property, Breve E, MaxUnramifiedCompletion.frobenius E] g) := by
    rw [BialgEquiv.twistedFrobenius_def, hq, hq]
    exact t.twistedMapValue_chevalleyGraphBialgEquiv ht _ _ g
  have hV : ((chevalley (𝓞 K) K ∅ D).brevePoints v (Set.notMem_empty v)).comap
      q.toMulEquiv.toMonoidHom = (ι[E]).range := Subgroup.ext fun g ↦ by
    refine Iff.trans ?_ (baseChangePointsMulEquiv_mem_brevePoints_chevalley_iff (D := D)
      (Set.notMem_empty v))
    rw [← hq]
    exact Subgroup.mem_comap
  obtain ⟨Ψ, hΨ⟩ := exists_map_eq_fixedSubgroup_inf_comap q hF Φ hΦ
  refine ⟨w, s, Ψ, hw, hs, hΨ.trans ?_⟩
  rw [t.map_fixedSubgroup_chevalleyGraphAut_comp_map_integerFrobenius ht, inf_comm, hV]

/-- **The Cartan decomposition of a quasi-split group at almost all places.** For almost all finite
places `v ∉ S` of `K` there are a place `w` of `L` above `v`, an arithmetic Frobenius element `s` at
`w`, and an isomorphism `Ψ` of `G(K_v)` with the fixed points of `F = γ_(c s) ∘ 𝒢(φ)` in
`𝒢(Breve K_v)` as in `eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut`,
such that the following holds for every uniformizer of `K_v`, with image `π` in `Breve K_v`. For
each dominant cocharacter `l` of the torus of `𝒢` which is invariant under the symmetry `c s` of the
Dynkin diagram, the torus point `T(π^l)` is the image under `Ψ` of a point `θ l` of `G(K_v)`, and
every point of `G(K_v)` lies in the double coset `𝓗(𝒪_v) (θ l) 𝓗(𝒪_v)` of exactly one such `l`. -/
theorem eventually_exists_existsUnique_mem_doubleCoset_localPoints
    (hc : ∀ s h, e.symm (1 ⊗ₜ t.chevalleyGraphBialgEquiv ht (c s).property K h) =
      s • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ hv : v ∉ S,
      ∃ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[K] L)
        (Ψ : AdelicPoints.LocalPoints (𝓞 K) K H v ≃ₜ* fixedSubgroup
          Φ[(c s).property, Breve (v.adicCompletion K),
            MaxUnramifiedCompletion.frobenius (v.adicCompletion K)]),
        w.asIdeal.LiesOver v.asIdeal ∧ IsArithFrobAt (𝓞 K) s w.asIdeal ∧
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
  filter_upwards [M.eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut ht e
    hc] with v h hv
  obtain ⟨w, s, Ψ, hw, hs, hΨ⟩ := h hv
  refine ⟨w, s, Ψ, hw, hs, hΨ, fun p π hp hπ ↦ ?_⟩
  let j := (fixedSubgroup _).subtype.comp Ψ.toMonoidHom
  have hj : Function.Injective j := Subtype.val_injective.comp Ψ.injective
  let θ (l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧
      ∀ i, l ((c s : Equiv.Perm (Fin t.rank)) i) = l i}) :=
    Ψ.symm ⟨_, (t.chevalleyGraphAut_map_frobenius_torusPoints_zpow_eq_iff ht (c s).property hp hπ
      l).mpr l.property.2⟩
  have hθ (l) : j (θ l) = (t.scChevalleyDatum ht).torusPoints _ fun i ↦ π ^ (l : _ → ℤ) i :=
    congrArg Subtype.val (Ψ.apply_symm_apply _)
  refine ⟨θ, hθ, fun g ↦ (existsUnique_congr fun l ↦ ?_).mp
    (t.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_frobenius_eq ht
      (c s).property hp hπ (g := j g) (Ψ g).property)⟩
  rw [← hΨ, ← DoubleCoset.map_mem_doubleCoset_map_iff (φ := j)
    ((j.ker_eq_bot_iff.mpr hj).trans_le bot_le), hθ]

/-- **The Hecke algebra of a quasi-split group is commutative at almost all places.** Let `G` be a
form over a number field `K` of the simply connected Chevalley group `𝒢` of type `t`, split over a
finite Galois extension `L`, whose cocycle takes its values in the graph automorphisms of `𝒢`, and
let `M` be an integral model of `G` away from `S`. For almost all finite places `v` of `K`, the
Hecke algebra of `(G(K_v), M.level v)` is commutative, for every commutative semiring of
coefficients. -/
theorem eventually_isMulCommutative_heckeFunctionAlgebra_level
    (hc : ∀ s h, e.symm (1 ⊗ₜ t.chevalleyGraphBialgEquiv ht (c s).property K h) =
      s • e.symm (1 ⊗ₜ h)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (A : Type*) [CommSemiring A],
      IsMulCommutative ((M.level v).HeckeFunctionAlgebra A) := by
  filter_upwards [M.eventually_exists_map_localPoints_eq_map_fixedSubgroup_chevalleyGraphAut ht e
    hc] with v h A _
  by_cases hv : v ∈ S
  -- At a place of `S` the level is the whole group, and the identity satisfies Gelfand's condition.
  · refine ⟨⟨Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset (.refl _) fun g ↦ ?_⟩⟩
    rw [M.level_of_mem hv]
    exact ⟨g⁻¹ * g⁻¹, trivial, 1, trivial, by simp⟩
  obtain ⟨w, s, Ψ, -, -, hΨ⟩ := h hv
  rw [M.level_of_notMem hv]
  let E := v.adicCompletion K
  let j := (fixedSubgroup _).subtype.comp Ψ.toMonoidHom
  have hj : Function.Injective j := Subtype.val_injective.comp Ψ.injective
  -- Transport the Chevalley involution of the fixed points to `G(K_v)`.
  let τ := (t.scChevalleyDatum ht).chevalleyInvolution (Breve E)
  have hτ : (τ : _ →* _).comp Φ[(c s).property, Breve E, MaxUnramifiedCompletion.frobenius E] =
      Φ[(c s).property, Breve E, MaxUnramifiedCompletion.frobenius E].comp τ :=
    MonoidHom.ext (t.chevalleyInvolution_chevalleyGraphAut_map_frobenius ht _)
  let θ := (Ψ.toMulEquiv.trans (fixedSubgroupCongr τ hτ)).trans Ψ.symm.toMulEquiv
  have hθ (g) : j (θ g) = τ (j g) :=
    (congrArg Subtype.val (Ψ.apply_symm_apply _)).trans (coe_fixedSubgroupCongr_apply τ hτ (Ψ g))
  refine ⟨⟨Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset θ fun g ↦ ?_⟩⟩
  obtain ⟨a, ha, b, hb, h⟩ :=
    t.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_frobenius_eq ht
      (c s).property (g := j g) (Ψ g).property
  rw [← hΨ] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a, ha, b, hb, hj (by rw [hθ, map_inv, h, map_mul, map_mul])⟩

end Form

end IntegralModel.SIntegerModel

end TauCeti
