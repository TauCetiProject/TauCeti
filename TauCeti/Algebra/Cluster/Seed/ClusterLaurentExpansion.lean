/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.CommonLaurent
public import TauCeti.Algebra.Cluster.Seed.Regular
public import TauCeti.Algebra.MonoidAlgebra.MapRingHom
public import TauCeti.Algebra.MvPolynomial.Laurent.Partial
public import TauCeti.RingTheory.Localization.TotalQuotient

/-!
# Cluster Laurent expansions of classical seeds

For a classical seed `s` (unit parameter `1`) and a reachable chart `t` with
`s.clusterAlgebra S ≤ t.chartAlgebra Set.univ`, `Seed.clusterLaurentExpansion` is the injective
algebra map `s.clusterAlgebra S →ₐ[R] LaurentRing R I` restricting the inverse of
`t.laurentChart`. It is characterized by evaluation along `t.laurentChart`, has explicit
finite-support coefficient expansions, and commutes with re-rooting, simultaneous relabelling,
and injective local ambient transport.

The containment hypothesis holds for every generating seed over a domain, with arbitrary frozen
rows: `Seed.IsGenerating.clusterAlgebra_le_chartAlgebra_univ` transports the seed to the fraction
field of its Laurent ring and applies the common Laurent theorem
`Seed.clusterAlgebra_le_chartAlgebra` there.

The range of a Laurent chart is the full-inversion chart algebra, and a Laurent polynomial lands in
`s.chartAlgebra S` exactly when its negative exponents occur at mutable or selected frozen indices.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  Theorem 3.1.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §3.
-/

public section

noncomputable section

namespace TauCeti.Seed

section ChartRange

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Semiring B] [Algebra R B]

/-- The range of a classical seed's Laurent chart equals its full-inversion chart algebra. -/
theorem range_laurentChart_eq_chartAlgebra_univ (s : Seed c row 1 B) :
    s.laurentChart.range = s.chartAlgebra Set.univ := by
  rw [s.chartAlgebra_univ_eq_range]
  let e := QuantumTorus.untwistedEquiv (R := R) (L := I →₀ ℤ) 1 s.form (fun _ _ ↦ one_zpow _)
  ext x
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨e.symm p, ?_⟩
    rw [laurentChart_eq_untwistedEquiv, BasedChart.untwistedEquiv_apply, AlgHom.comp_apply,
      AlgEquiv.toAlgHom_apply]
  · rintro ⟨q, rfl⟩
    refine ⟨e q, ?_⟩
    rw [laurentChart_eq_untwistedEquiv, BasedChart.untwistedEquiv_apply, AlgHom.comp_apply,
      AlgEquiv.toAlgHom_apply, e.symm_apply_apply]

/-- A Laurent polynomial evaluates into `s.chartAlgebra S` precisely when its negative
exponents occur only at mutable indices or selected frozen indices. -/
theorem laurentChart_mem_chartAlgebra_iff (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) (p : LaurentRing R I) :
    s.laurentChart p ∈ s.chartAlgebra S ↔
      p ∈ LaurentRing.partiallyLaurent R (Set.range row ∪ Subtype.val '' S) := by
  let e := QuantumTorus.untwistedEquiv (R := R) (L := I →₀ ℤ) (1 : Rˣ) s.form
    (fun _ _ ↦ one_zpow _)
  have he : s.laurentChart p = s.chart.eval (e.symm p) := by
    rw [laurentChart_eq_untwistedEquiv, BasedChart.untwistedEquiv_apply, AlgHom.comp_apply,
      AlgEquiv.toAlgHom_apply]
  rw [he, s.eval_mem_chartAlgebra_iff, LaurentRing.mem_partiallyLaurent_iff]
  have hsupp : ((QuantumTorus.basis (R := R) 1 s.form).repr (e.symm p)).support =
      p.coeff.support := by
    ext a
    simp only [Finsupp.mem_support_iff, ne_eq]
    have hc := QuantumTorus.coeff_untwistedEquiv (R := R) (L := I →₀ ℤ) (u := 1)
      (Λ := s.form) (fun _ _ ↦ one_zpow _) (e.symm p) a
    rw [e.apply_symm_apply] at hc
    rw [hc]
  rw [hsupp, Set.subset_def]
  simp only [SetLike.mem_coe, mem_chartExponents, Set.mem_union, Set.mem_image]
  refine ⟨fun h m hm i hi ↦ ?_, fun h m hm i hi hS ↦ ?_⟩
  · have hm' : i ∉ Set.range row := fun hr ↦ hi (Or.inl hr)
    exact h m hm i hm' fun hS ↦ hi (Or.inr ⟨⟨i, hm'⟩, hS, rfl⟩)
  · exact h m hm i (by rintro (hm' | ⟨j, hj, rfl⟩); exacts [hi hm', hS hj])

/-- Changing coefficients along `ψ : R' →+* R` and evaluating in a Laurent chart sends a scalar
`r` to `ψ r`. -/
theorem laurentChart_mapRingHom_algebraMap {R' : Type*} [CommSemiring R'] (s : Seed c row 1 B)
    (ψ : R' →+* R) (r : R') :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ (algebraMap R' (LaurentRing R' I) r)) =
      algebraMap R B (ψ r) := by
  rw [← RingHom.comp_apply (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ),
    AddMonoidAlgebra.mapRingHom_comp_algebraMap, RingHom.comp_apply, AlgHom.commutes]

end ChartRange

section ClusterLaurentExpansion

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
  [Semiring B] [Algebra R B]

/-- The injective expansion homomorphism `A_S →ₐ[R] LaurentRing R I` into a chart `t`
satisfying `s.clusterAlgebra S ≤ t.chartAlgebra Set.univ`. For generating seeds over a domain
this containment is `IsGenerating.clusterAlgebra_le_chartAlgebra_univ` (with `t = s`). -/
def clusterLaurentExpansion (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row})
    {t : Seed c row 1 B} (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) :
    s.clusterAlgebra S →ₐ[R] LaurentRing R I :=
  s.realizeClusterAlgebra S t.laurentChart t.laurentChart_injective
    (fun _ hv ↦ (range_laurentChart_eq_chartAlgebra_univ t).symm ▸
      hle (s.clusterVariables_subset_clusterAlgebra S hv))
    (fun j ↦ (range_laurentChart_eq_chartAlgebra_univ t).symm ▸
      hle (s.frozen_coordinate_mem_clusterAlgebra S j))
    (fun _ hj ↦ (range_laurentChart_eq_chartAlgebra_univ t).symm ▸
      hle (s.inv_frozen_mem_clusterAlgebra S hj))

/-- Evaluating the cluster Laurent expansion along `t.laurentChart` recovers the cluster-algebra
element in `B`. -/
@[simp]
theorem laurentChart_clusterLaurentExpansion (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) (x : s.clusterAlgebra S) :
    t.laurentChart (s.clusterLaurentExpansion S hle x) = (x : B) :=
  s.apply_realizeClusterAlgebra S t.laurentChart t.laurentChart_injective _ _ _ x

/-- Expanding cluster-algebra elements into a Laurent chart is injective. -/
theorem clusterLaurentExpansion_injective (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) :
    Function.Injective (s.clusterLaurentExpansion S hle) :=
  s.realizeClusterAlgebra_injective S t.laurentChart t.laurentChart_injective _ _ _

/-- Any algebra map into the Laurent ring whose composition with `t.laurentChart` is the
ambient inclusion agrees with `clusterLaurentExpansion`. -/
theorem clusterLaurentExpansion_unique (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ)
    (φ : s.clusterAlgebra S →ₐ[R] LaurentRing R I)
    (hφ : ∀ x, t.laurentChart (φ x) = (x : B)) :
    φ = s.clusterLaurentExpansion S hle :=
  s.realizeClusterAlgebra_unique S t.laurentChart t.laurentChart_injective _ _ _ φ hφ

/-- A Laurent polynomial whose image under `t.laurentChart` equals `x` is the cluster Laurent
expansion of `x`. -/
theorem clusterLaurentExpansion_eq_of_laurentChart_eq (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) {x : s.clusterAlgebra S}
    {p : LaurentRing R I} (hp : t.laurentChart p = (x : B)) :
    s.clusterLaurentExpansion S hle x = p :=
  s.realizeClusterAlgebra_eq_of_apply_eq S t.laurentChart t.laurentChart_injective _ _ _ hp

/-- In its own chart, the cluster Laurent expansion of an initial coordinate is the
corresponding Laurent variable. -/
@[simp]
theorem clusterLaurentExpansion_coordinate (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) (hle : s.clusterAlgebra S ≤ s.chartAlgebra Set.univ)
    (i : I) :
    s.clusterLaurentExpansion S hle ⟨_, coordinate_mem_clusterAlgebra (Reachable.refl s) S i⟩ =
      LaurentRing.X i :=
  s.clusterLaurentExpansion_eq_of_laurentChart_eq S hle (s.laurentChart_X i)

/-- In its own chart, the cluster Laurent expansion of a selected frozen inverse is the
corresponding inverse Laurent monomial. -/
@[simp]
theorem clusterLaurentExpansion_inv_frozen (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) (hle : s.clusterAlgebra S ≤ s.chartAlgebra Set.univ)
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    s.clusterLaurentExpansion S hle ⟨_, s.inv_frozen_mem_clusterAlgebra S hj⟩ =
      AddMonoidAlgebra.single (-Finsupp.single j.val (1 : ℤ)) (1 : R) := by
  apply s.clusterLaurentExpansion_eq_of_laurentChart_eq S hle
  rw [laurentChart_single, one_smul, ← s.chart.monomial_inv s.isAlt]

/-- Explicit finite-support coefficient expansion of a cluster-algebra element in `t`. -/
theorem sum_support_clusterLaurentExpansion (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) (x : s.clusterAlgebra S) :
    ∑ a ∈ (s.clusterLaurentExpansion S hle x).coeff.support,
        (s.clusterLaurentExpansion S hle x).coeff a • (t.chart.monomial a : B) = (x : B) := by
  let p := s.clusterLaurentExpansion S hle x
  have hsum : p = ∑ a ∈ p.coeff.support, AddMonoidAlgebra.single a (p.coeff a) := by
    simpa only [Finsupp.sum, AddMonoidAlgebra.single] using
      (AddMonoidAlgebra.sum_coeff_single p).symm
  calc
    ∑ a ∈ p.coeff.support, p.coeff a • (t.chart.monomial a : B)
        = ∑ a ∈ p.coeff.support, t.laurentChart (AddMonoidAlgebra.single a (p.coeff a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [laurentChart_single]
    _ = t.laurentChart p := by
      rw [← map_sum, ← hsum]
    _ = (x : B) := s.laurentChart_clusterLaurentExpansion S hle x

/-- The cluster Laurent expansion agrees with untwisting the seed's quantum-torus expansion. -/
theorem clusterLaurentExpansion_eq_untwistedEquiv_laurentExpansion (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) (x : s.clusterAlgebra S) :
    s.clusterLaurentExpansion S hle x =
      QuantumTorus.untwistedEquiv (1 : Rˣ) t.form (fun _ _ ↦ one_zpow _)
        (t.laurentExpansion Set.univ ⟨x, hle x.property⟩) := by
  apply s.clusterLaurentExpansion_eq_of_laurentChart_eq S hle
  rw [laurentChart_eq_untwistedEquiv, BasedChart.untwistedEquiv_apply, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply, t.eval_laurentExpansion]

/-- Re-rooting at a reachable seed preserves the Laurent expansion in any chart `t`. -/
theorem clusterLaurentExpansion_reroot {s u : Seed c row 1 B} (hsu : s.Reachable u)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) (x : s.clusterAlgebra S) :
    u.clusterLaurentExpansion S (t := t) (by rw [hsu.clusterAlgebra_eq S]; exact hle)
        ⟨(x : B), by rw [hsu.clusterAlgebra_eq S]; exact x.property⟩ =
      s.clusterLaurentExpansion S hle x := by
  have hle' : u.clusterAlgebra S ≤ t.chartAlgebra Set.univ := by
    rw [hsu.clusterAlgebra_eq S]
    exact hle
  let x' : u.clusterAlgebra S := ⟨(x : B), by rw [hsu.clusterAlgebra_eq S]; exact x.property⟩
  exact u.clusterLaurentExpansion_eq_of_laurentChart_eq S hle' (x := x')
    (s.laurentChart_clusterLaurentExpansion S hle x)

/-- Simultaneous relabelling commutes with the cluster Laurent expansion via `renameEquiv`. -/
theorem clusterLaurentExpansion_reindex {I' K' : Type*} [Fintype I'] [DecidableEq I']
    [DecidableEq K'] {row' : K' ↪ I'} (eI : I ≃ I') (eK : K ≃ K')
    (hr : ∀ k, eI (row k) = row' (eK k)) (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ) (x : s.clusterAlgebra S) :
    (reindex eI eK hr s).clusterLaurentExpansion (frozenEquiv eI eK hr '' S)
        (t := reindex eI eK hr t)
        (by
          rw [clusterAlgebra_reindex_image]
          have huniv : frozenEquiv eI eK hr '' Set.univ = Set.univ :=
            Set.image_univ_of_surjective (frozenEquiv eI eK hr).surjective
          rw [← huniv, chartAlgebra_reindex_image]
          exact hle)
        ⟨(x : B), (clusterAlgebra_reindex_image eI eK hr s S).symm ▸ x.property⟩ =
      LaurentRing.renameEquiv R eI (s.clusterLaurentExpansion S hle x) := by
  have hcomp : (reindex eI eK hr t).laurentChart.comp (LaurentRing.renameEquiv R eI).toAlgHom =
      t.laurentChart := by
    apply LaurentRing.algHom_ext
    intro i
    simp [reindex_monomial]
  apply (reindex eI eK hr s).clusterLaurentExpansion_eq_of_laurentChart_eq
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using
    (DFunLike.congr_fun hcomp (s.clusterLaurentExpansion S hle x)).trans
      (s.laurentChart_clusterLaurentExpansion S hle x)

/-- An injective local ambient algebra map commutes with the cluster Laurent expansion. -/
theorem clusterLaurentExpansion_map {B' : Type*} [Semiring B'] [Algebra R B']
    (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra Set.univ)
    (f : B →ₐ[R] B') (hf : Function.Injective f) [IsLocalHom f] (x : s.clusterAlgebra S) :
    (s.map f hf).clusterLaurentExpansion S (t := t.map f hf)
        (by
          rw [clusterAlgebra_map f hf s S, t.chartAlgebra_map Set.univ f hf]
          exact Subalgebra.map_mono hle)
        ⟨f x, (clusterAlgebra_map f hf s S).symm ▸ Subalgebra.mem_map.mpr ⟨x, x.property, rfl⟩⟩ =
      s.clusterLaurentExpansion S hle x := by
  have hcomp : (t.map f hf).laurentChart = f.comp t.laurentChart := by
    apply LaurentRing.algHom_ext
    intro i
    simp
  apply (s.map f hf).clusterLaurentExpansion_eq_of_laurentChart_eq
  rw [hcomp, AlgHom.comp_apply, s.laurentChart_clusterLaurentExpansion S hle x]

end ClusterLaurentExpansion

section Generating

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [IsDomain R] [Fintype I]
  [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
  [Semiring B] [Algebra R B]

/-- **Laurent containment for generating seeds**: for a generating classical seed over a domain,
with arbitrary frozen rows, every cluster algebra `A_S` lies in the initial chart algebra with all
frozen coordinates inverted. The seed is transported to the fraction field of its Laurent ring,
where the common Laurent theorem applies. -/
theorem IsGenerating.clusterAlgebra_le_chartAlgebra_univ {s : Seed c row 1 B}
    (hs : s.IsGenerating) (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chartAlgebra Set.univ := by
  let L := LaurentRing R I
  let g : B ≃ₐ[R] FractionRing L :=
    hs.equivTotalQuotient.symm.trans
      ((FractionRing.algEquiv L (TotalQuotient L)).symm.restrictScalars R)
  let f : B →ₐ[R] FractionRing L := g
  have hf : Function.Injective f := g.injective
  have : IsLocalHom f := ⟨fun a ha ↦ by simpa [f] using ha.map g.symm⟩
  have h := (s.map f hf).clusterAlgebra_le_chartAlgebra S (.refl _)
  rw [clusterAlgebra_map f hf, s.chartAlgebra_map Set.univ f hf] at h
  intro x hx
  obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
  rwa [hf hyx] at hy

end Generating

end TauCeti.Seed
