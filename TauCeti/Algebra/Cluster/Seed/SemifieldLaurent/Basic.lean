/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.Separation

/-!
# Laurent expansions over arbitrary coefficient semifields

For any coefficient semifield `P` and skew-symmetrizable matrix `B`, the formal normalized
Laurent polynomial `ExchangeMatrix.normalizedLaurent B y w j` over `ℤ[P]` is obtained from
the integral principal Laurent polynomial `B.principalLaurent w j` by specializing the
principal coefficient variables to `y` and dividing by the realized F-polynomial value
`Qsf.eval y (B.principalFPolynomial w j)`.

Over `ℤ[P]`, every generating normalized binomial seed has the Laurent property and therefore
satisfies `A_S ≤ U_S` for every frozen inverse set `S` (here `I = K`, so `S = ∅`). For any
classical seed with `A_S ≤ L_{univ, t}`, `Seed.clusterLaurentExpansion` constructs the
injective expansion homomorphism `s.clusterAlgebra S →ₐ[R] LaurentRing R I` into any
reachable chart, compatibly with re-rooting, simultaneous relabelling, and injective local
ambient transport.

For geometric binary seeds over `ℤ` in a field `F`, `Seed.existsUnique_laurentExpansion_of_isBinary`
and `Seed.exists_laurentExpansion_of_isBinary` lift the initial Laurent chart to a field map
from `FractionRing (MvPolynomial (K ⊕ J) ℤ)` and deduce the Laurent phenomenon with
nonnegative frozen exponents, giving `A_S ≤ U_S` for every frozen inverse set `S`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  Theorem 3.1.
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math.
  154 (2003), Proposition 11.2.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §§2–3 and Theorem 3.7.
-/

public section

noncomputable section

namespace TauCeti

open CoefficientSemifield

namespace ExchangeMatrix

section NormalizedLaurent

variable {P K : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]

/-- The formal integral Laurent representative over `ℤ[P]` of the `j`-th cluster variable
reached along `w` from initial coefficients `y`, obtained by specializing the principal
Laurent polynomial and dividing by the realized F-polynomial denominator. -/
def normalizedLaurent (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (w : List K) (j : K) : LaurentRing (MonoidAlgebra ℤ P) K :=
  MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹ •
    LaurentRing.aeval (R := ℤ)
      (Sum.elim LaurentRing.unitX fun k ↦
        Units.map (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (y k)))
      (B.principalLaurent w j)

/-- Unfolds `normalizedLaurent`. -/
theorem normalizedLaurent_def (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (w : List K) (j : K) :
    B.normalizedLaurent y w j =
      MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹ •
        LaurentRing.aeval (R := ℤ)
          (Sum.elim LaurentRing.unitX fun k ↦
            Units.map
              (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
              ((MonoidAlgebra.of ℤ P).toHomUnits (y k)))
          (B.principalLaurent w j) :=
  (rfl)

/-- Before any mutations, the formal Laurent representative is the initial variable `X j`. -/
@[simp]
theorem normalizedLaurent_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (j : K) :
    B.normalizedLaurent y [] j = LaurentRing.X j := by
  rw [normalizedLaurent_def, B.principalFPolynomial_nil, map_one, inv_one, map_one, one_smul,
    B.principalLaurent_nil, LaurentRing.aeval_X]
  simp

/-- Appending a mutation leaves every nonpivot formal Laurent representative unchanged. -/
@[simp]
theorem normalizedLaurent_append_singleton_of_ne
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) {j k : K}
    (h : j ≠ k) :
    B.normalizedLaurent y (w ++ [k]) j = B.normalizedLaurent y w j := by
  simp [normalizedLaurent_def, h]

omit [Fintype K] [DecidableEq K] in
private theorem mapRingHom_mapDomainRingHom_smul {Q : Type*} [CoefficientSemifield Q]
    (φ : CoefficientSemifieldHom P Q) (r : MonoidAlgebra ℤ P)
    (p : LaurentRing (MonoidAlgebra ℤ P) K) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (r • p) =
      MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r •
        AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
          (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [smul_add, ha, hb]
  | single m a =>
    rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.mapRingHom_single,
      AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul,
      map_mul]

omit [Fintype K] [DecidableEq K] in
private theorem mapRingHom_aeval_eq {Q : Type*} [CoefficientSemifield Q]
    (φ : CoefficientSemifieldHom P Q) (y : K → P) (p : LaurentRing ℤ (K ⊕ K)) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (LaurentRing.aeval (R := ℤ) (Sum.elim LaurentRing.unitX fun k ↦
          Units.map
            (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
            ((MonoidAlgebra.of ℤ P).toHomUnits (y k))) p) =
      LaurentRing.aeval (R := ℤ) (Sum.elim LaurentRing.unitX fun k ↦
        Units.map
          (algebraMap (MonoidAlgebra ℤ Q) (LaurentRing (MonoidAlgebra ℤ Q) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ Q).toHomUnits (φ (y k)))) p := by
  let ψ : MonoidAlgebra ℤ P →+* MonoidAlgebra ℤ Q :=
    MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom
  let F : LaurentRing (MonoidAlgebra ℤ P) K →ₐ[ℤ] LaurentRing (MonoidAlgebra ℤ Q) K :=
    { AddMonoidAlgebra.mapRingHom (K →₀ ℤ) ψ with
      commutes' := fun n ↦ by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_ofClass, Algebra.algebraMap_eq_smul_one, map_zsmul, map_one] }
  -- Unfold `F` and `AlgHom.comp` to match `AddMonoidAlgebra.mapRingHom`.
  change (F.comp (LaurentRing.aeval (R := ℤ) _)) p = _
  congr 1
  apply LaurentRing.algHom_ext
  intro i
  cases i with
  | inl k =>
    rw [AlgHom.comp_apply, LaurentRing.aeval_X, Sum.elim_inl, LaurentRing.val_unitX,
      LaurentRing.aeval_X, Sum.elim_inl, LaurentRing.val_unitX]
    exact LaurentRing.mapRingHom_X ψ k
  | inr k =>
    have halg (r : MonoidAlgebra ℤ P) :
        F (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K) r) =
          algebraMap (MonoidAlgebra ℤ Q) (LaurentRing (MonoidAlgebra ℤ Q) K) (ψ r) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (mapRingHom_mapDomainRingHom_smul φ r 1).trans (by simp [ψ])
    rw [AlgHom.comp_apply, LaurentRing.aeval_X, Sum.elim_inr, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MonoidHom.coe_toHomUnits,
      LaurentRing.aeval_X, Sum.elim_inr, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MonoidHom.coe_toHomUnits, halg]
    congr 2
    simp [ψ, MonoidAlgebra.of_apply]

/-- Coefficient-semifield homomorphisms commute with forming the formal Laurent
representatives over `ℤ[P]`. -/
theorem mapRingHom_normalizedLaurent {Q : Type*} [CoefficientSemifield Q]
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (φ : CoefficientSemifieldHom P Q) (w : List K) (j : K) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (B.normalizedLaurent y w j) =
      B.normalizedLaurent (φ ∘ y) w j := by
  let ψ : MonoidAlgebra ℤ P →+* MonoidAlgebra ℤ Q :=
    MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom
  have hden : ψ (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹) =
      MonoidAlgebra.of ℤ Q (Qsf.eval (φ ∘ y) (B.principalFPolynomial w j))⁻¹ := by
    rw [← Qsf.map_eval φ y (B.principalFPolynomial w j)]
    simp [ψ, MonoidAlgebra.of_apply]
  rw [normalizedLaurent_def, normalizedLaurent_def, mapRingHom_mapDomainRingHom_smul, hden,
    mapRingHom_aeval_eq]
  rfl

end NormalizedLaurent

end ExchangeMatrix

namespace Seed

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

/-- For a square seed (`row = Embedding.refl`), every frozen-inverse subset gives the full-inversion
chart algebra. -/
theorem chartAlgebra_eq_chartAlgebra_univ_of_refl [Fintype K] [DecidableEq K]
    (s : Seed c (Function.Embedding.refl K) 1 B)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.chartAlgebra S = s.chartAlgebra Set.univ := by
  have hS : S = Set.univ := by
    ext j
    exact (j.property ⟨j.val, rfl⟩).elim
  rw [hS]

end ChartRange

section ClusterLaurentExpansion

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
  [Semiring B] [Algebra R B]

/-- The injective expansion homomorphism `A_S →ₐ[R] LaurentRing R I` into a chart `t`
satisfying `s.clusterAlgebra S ≤ t.chartAlgebra Set.univ`. -/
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

section CoefficientSemifieldLaurent

variable {P K F : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **L8 (expansion formula)**: for a generating normalized binomial seed over `ℤ[P]`, evaluating
the formal Laurent representative `normalizedLaurent` in the initial chart recovers the reached
cluster coordinate. -/
theorem IsMutationWord.laurentChart_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (B.normalizedLaurent y w j) =
      (t.chart.monomial (Finsupp.single j 1) : F) := by
  let d := Qsf.eval y (B.principalFPolynomial w j)
  rw [ExchangeMatrix.normalizedLaurent_def, map_smul, Algebra.smul_def,
    h.laurentChart_aeval_eq_coordinate_mul_principalFPolynomial hs hstate
      (B.toPolynomialFractionRing_principalLaurent w j)]
  have hinv : algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P d⁻¹) *
      algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P d) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rw [← mul_assoc, mul_comm (algebraMap _ F _) (t.chart.monomial (Finsupp.single j 1) : F),
    mul_assoc, hinv, mul_one]

/-- Every coordinate reached from a generating normalized binomial seed over `ℤ[P]` lies in
every reachable chart algebra with any frozen inverse set. -/
theorem Reachable.coordinate_mem_chartAlgebra_of_ofNormalizedBinomials
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (ht : s.Reachable t) (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : F) ∈ s.chartAlgebra S := by
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  rw [s.chartAlgebra_eq_chartAlgebra_univ_of_refl S, ← range_laurentChart_eq_chartAlgebra_univ,
    AlgHom.mem_range]
  exact ⟨B.normalizedLaurent y w j, hw.laurentChart_normalizedLaurent hs hstate j⟩

/-- **L8 (`A ≤ U` over `ℤ[P]`)**: for any generating normalized binomial seed over `ℤ[P]`,
every cluster algebra is contained in the upper cluster algebra. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_ofNormalizedBinomials
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  intro t ht _ hx
  obtain ⟨v, hv, k, rfl⟩ := mem_clusterVariables_iff.mp hx
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  exact Reachable.coordinate_mem_chartAlgebra_of_ofNormalizedBinomials
    (hw.isGenerating hs) (hw.state_eq_ofNormalizedBinomials hstate) (ht.symm.trans hv) S k

/-- In the initial chart of a generating normalized binomial seed over `ℤ[P]`, the cluster
Laurent expansion of a reached coordinate is `B.normalizedLaurent y w j`. -/
theorem IsMutationWord.clusterLaurentExpansion_coordinate_eq_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra Set.univ) (j : K) :
    s.clusterLaurentExpansion S hle
        ⟨(t.chart.monomial (Finsupp.single j 1) : F),
          mutable_coordinate_mem_clusterVariables h.reachable j |>
            s.clusterVariables_subset_clusterAlgebra S⟩ =
      B.normalizedLaurent y w j :=
  s.clusterLaurentExpansion_eq_of_laurentChart_eq S hle
    (h.laurentChart_normalizedLaurent hs hstate j)

end CoefficientSemifieldLaurent

end Seed

namespace ExchangeMatrix

section FormalExchange

variable {P K : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]

private theorem normalizedLaurent_append_singleton_mul_of_isGenerating
    {F : Type*} [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) (k : K)
    (s₀ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F)
    (hs₀ : s₀.IsGenerating) (hs₀_state : s₀.state = ExchangeData.ofNormalizedBinomials B y) :
    B.normalizedLaurent y (w ++ [k]) k * B.normalizedLaurent y w k =
      MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k + 1)⁻¹ •
        (MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k) •
            ∏ i : {i : K // i ≠ k},
              B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁺.toNat +
          ∏ i : {i : K // i ≠ k},
            B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
  let htot := Seed.isTotal_isGenerating_ofCoefficientSemifield (P := P) (I := K) (K := K)
    (row := Function.Embedding.refl K) (F := F)
  let t₁ := htot.mutationWord ⟨s₀, hs₀⟩ w
  have ht₁ : s₀.IsMutationWord w t₁.val := htot.isMutationWord_mutationWord ⟨s₀, hs₀⟩ w
  let t₂ := htot.mutation t₁ k
  have hstep : t₁.val.IsMutation k t₂.val := htot.isMutation_mutation t₁ k
  have ht₂ : s₀.IsMutationWord (w ++ [k]) t₂.val :=
    ht₁.append (Seed.isMutationWord_singleton_iff.mpr hstep)
  apply s₀.laurentChart_injective
  have hl (a : K) : s₀.laurentChart (B.normalizedLaurent y w a) =
      (t₁.val.chart.monomial (Finsupp.single a 1) : F) :=
    ht₁.laurentChart_normalizedLaurent hs₀ hs₀_state a
  have hl' : s₀.laurentChart (B.normalizedLaurent y (w ++ [k]) k) =
      (t₂.val.chart.monomial (Finsupp.single k 1) : F) :=
    ht₂.laurentChart_normalizedLaurent hs₀ hs₀_state k
  simp only [map_mul, map_smul, map_add, map_prod, map_pow, hl, hl']
  have hex := t₁.val.exchangeElement_mul_coordinate_ofNormalizedBinomials
    (ht₁.state_eq_ofNormalizedBinomials hs₀_state) k
  rw [← hstep.coordinate_eq] at hex
  simp only [Function.Embedding.refl_apply, MonoidHom.coe_toHomUnits] at hex
  convert hex <;> rfl

/-- In `LaurentRing (MonoidAlgebra ℤ P) K`, the formal Laurent representatives obey the
normalized binomial exchange relation at every step of every mutation word. -/
theorem normalizedLaurent_append_singleton_mul
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) (k : K) :
    B.normalizedLaurent y (w ++ [k]) k * B.normalizedLaurent y w k =
      MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k + 1)⁻¹ •
        (MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k) •
            ∏ i : {i : K // i ≠ k},
              B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁺.toNat +
          ∏ i : {i : K // i ≠ k},
            B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
  let L := LaurentRing (MonoidAlgebra ℤ P) K
  let d := ExchangeData.ofNormalizedBinomials B y
  have hd : d.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) :=
    ExchangeData.isNormalized_ofNormalizedBinomials _ _ _
  let s₀ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 (FractionRing L) :=
    Seed.ofLaurentChart d hd (Algebra.algHom (MonoidAlgebra ℤ P) L (FractionRing L))
      (IsFractionRing.injective L (FractionRing L))
  have hs₀ : s₀.IsGenerating := by
    let e := (FractionRing.algEquiv L (TotalQuotient L)).symm
    refine (Seed.isGenerating_iff s₀).mpr ⟨AlgEquiv.ofCommutes e.toRingEquiv fun r ↦ ?_, ?_⟩
    · have halg : algebraMap (MonoidAlgebra ℤ P) (TotalQuotient L) r =
          algebraMap L _ (algebraMap (MonoidAlgebra ℤ P) L r) :=
        IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) L _ r
      rw [AlgEquiv.coe_toRingEquiv, halg, e.commutes]
      exact (IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) L (FractionRing L) r).symm
    · intro p
      have hchart : s₀.laurentChart = Algebra.algHom (MonoidAlgebra ℤ P) L (FractionRing L) :=
        Seed.laurentChart_ofLaurentChart _ _ _ _
      rw [hchart, AlgEquiv.ofCommutes_apply, AlgEquiv.coe_toRingEquiv, e.commutes]
      rfl
  exact normalizedLaurent_append_singleton_mul_of_isGenerating B y w k s₀ hs₀
    (Seed.ofLaurentChart_state _ _ _ _)

end FormalExchange

end ExchangeMatrix

namespace Seed

section GeometricBinary

private theorem exists_algHom_classicalBinary_map_eq
    {K J F : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] [Field F]
    (s : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1 F)
    (hs : s.state.IsBinary) (hform : s.form = 0) :
    ∃ (φ : FractionRing (MvPolynomial (K ⊕ J) ℤ) →ₐ[ℤ] F) (hφ : Function.Injective φ),
      φ.comp LaurentRing.toPolynomialFractionRing = s.laurentChart ∧
        (classicalBinary s.state.exchange).map φ hφ = s := by
  let : Algebra (LaurentRing ℤ (K ⊕ J)) (FractionRing (MvPolynomial (K ⊕ J) ℤ)) :=
    LaurentRing.toPolynomialFractionRing.toRingHom.toAlgebra
  have : IsFractionRing (LaurentRing ℤ (K ⊕ J)) (FractionRing (MvPolynomial (K ⊕ J) ℤ)) :=
    LaurentRing.isFractionRing_toPolynomialFractionRing
  let φ : FractionRing (MvPolynomial (K ⊕ J) ℤ) →ₐ[ℤ] F :=
    { IsFractionRing.lift (A := LaurentRing ℤ (K ⊕ J))
        (K := FractionRing (MvPolynomial (K ⊕ J) ℤ)) (g := s.laurentChart.toRingHom)
        s.laurentChart_injective with
      commutes' := fun n ↦ by simp }
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  have hφ_comp : φ.comp LaurentRing.toPolynomialFractionRing = s.laurentChart := by
    refine LaurentRing.algHom_ext fun a ↦ ?_
    exact IsFractionRing.lift_algebraMap (A := LaurentRing ℤ (K ⊕ J))
      (K := FractionRing (MvPolynomial (K ⊕ J) ℤ)) (g := s.laurentChart.toRingHom)
      s.laurentChart_injective (LaurentRing.X a)
  refine ⟨φ, hφ_inj, hφ_comp, Seed.ext
    (ExchangeData.ext (by simp) (funext fun k ↦ by simp [hs.apply k])) (by simp [hform])
    fun a ↦ Units.ext ?_⟩
  have he : φ (LaurentRing.toPolynomialFractionRing (AddMonoidAlgebra.single a 1)) =
      (s.chart.monomial a : F) := by
    simpa only [AlgHom.comp_apply, laurentChart_single, one_smul] using
      AlgHom.congr_fun hφ_comp (AddMonoidAlgebra.single a 1)
  have hmon : ((classicalBinary s.state.exchange).chart.monomial a :
      FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      LaurentRing.toPolynomialFractionRing (AddMonoidAlgebra.single a 1) := by
    simpa only [laurentChart_single, Algebra.smul_def, map_one, one_mul] using
      AlgHom.congr_fun (laurentChart_classicalBinary s.state.exchange) (AddMonoidAlgebra.single a 1)
  simp only [map_monomial, Units.coe_map, AlgHom.coe_toMonoidHom, hmon, he]

private theorem existsUnique_laurentExpansion_of_isBinary_sum
    {K J F : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] [Field F]
    (s : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1 F)
    (hs : s.state.IsBinary) (hform : s.form = 0)
    {t : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1 F}
    (ht : s.Reachable t) (i : K ⊕ J) :
    ∃! p : LaurentRing ℤ (K ⊕ J),
      p ∈ LaurentRing.partiallyLaurent ℤ (Set.range Sum.inl) ∧
        s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : F) := by
  obtain ⟨φ, hφ_inj, hφ_comp, hmap⟩ := exists_algHom_classicalBinary_map_eq s hs hform
  obtain ⟨t₀, rfl, ht₀⟩ := (reachable_map_iff φ hφ_inj).mp (hmap.symm ▸ ht)
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht₀
  cases i with
  | inl k =>
    obtain ⟨p, ⟨hp_eq, hp_part⟩, _⟩ :=
      existsUnique_laurent_eq_subtractionFreeCoordinate s.state.exchange w k
    have hval : s.laurentChart p =
        ((t₀.map φ hφ_inj).chart.monomial (Finsupp.single (Sum.inl k) 1) : F) := by
      rw [← hφ_comp, AlgHom.comp_apply, hp_eq,
        ← hw.coordinate_classicalBinary_eq_toFractionRing k]
      simp
    exact ⟨p, ⟨hp_part, hval⟩, fun q ⟨_, hq⟩ ↦ s.laurentChart_injective (hq.trans hval.symm)⟩
  | inr j =>
    have hf : (t₀.map φ hφ_inj).chart.monomial (Finsupp.single (Sum.inr j) 1) =
        s.chart.monomial (Finsupp.single (Sum.inr j) 1) :=
      ht.frozen_coordinate_eq (by simp)
    refine ⟨LaurentRing.X (Sum.inr j), ⟨LaurentRing.X_mem_partiallyLaurent _, ?_⟩, fun q ⟨_, hq⟩ ↦
      s.laurentChart_injective ?_⟩
    · rw [hf, laurentChart_X]
    · rw [hq, hf, laurentChart_X]

private theorem renameEquiv_symm_mem_partiallyLaurent
    {I K J : Type*} {row : K ↪ I}
    (eI : I ≃ K ⊕ J) (hr : ∀ k, eI (row k) = Sum.inl k) {p₀ : LaurentRing ℤ (K ⊕ J)}
    (hp₀ : p₀ ∈ LaurentRing.partiallyLaurent ℤ (Set.range Sum.inl)) :
    LaurentRing.renameEquiv ℤ eI.symm p₀ ∈ LaurentRing.partiallyLaurent ℤ (Set.range row) := by
  rw [LaurentRing.mem_partiallyLaurent_iff] at hp₀ ⊢
  intro m hm a ha
  have ha' : eI a ∉ Set.range Sum.inl := by
    rintro ⟨k, hk⟩
    exact ha ⟨k, eI.injective (by simp only [hr k, hk])⟩
  have hp₀_eq : LaurentRing.rename eI (LaurentRing.renameEquiv ℤ eI.symm p₀) = p₀ := by
    simp [LaurentRing.renameEquiv_apply]
  have hm' : m.mapDomain eI ∈ p₀.coeff.support := by
    rw [Finsupp.mem_support_iff, ← hp₀_eq, LaurentRing.coeff_rename_mapDomain eI.injective]
    exact Finsupp.mem_support_iff.mp hm
  rw [← Finsupp.mapDomain_apply_of_injective eI.injective m a]
  exact hp₀ _ hm' (eI a) ha'

variable {I K F : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I} [Field F]

/-- **The geometric-type Laurent phenomenon**: every coordinate of every seed reachable from a
binary seed over `ℤ` in a field has a unique integral Laurent expansion in the initial chart,
with nonnegative frozen exponents. -/
theorem existsUnique_laurentExpansion_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    {t : Seed (CoefficientSystem.trivial ℤ) row 1 F} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing ℤ I,
      p ∈ LaurentRing.partiallyLaurent ℤ (Set.range row) ∧
        s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : F) := by
  let : Fintype K := Fintype.ofInjective row row.injective
  let eI : I ≃ K ⊕ {x : I // x ∉ Set.range row} :=
    (Equiv.Set.sumCompl (Set.range row)).symm.trans
      ((Equiv.ofInjective row row.injective).symm.sumCongr (Equiv.refl _))
  have hr : ∀ k, eI (row k) =
      (Function.Embedding.inl : K ↪ K ⊕ {x : I // x ∉ Set.range row}) ((Equiv.refl K) k) :=
    fun k ↦ by simp [eI, Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self k)]
  let s₀ := reindex eI (Equiv.refl K) hr s.withZeroForm
  have hs₀ : s₀.state.IsBinary := by
    rw [reindex_state, ExchangeData.isBinary_reindex_iff]
    simpa using hs
  obtain ⟨p₀, ⟨hp₀_part, hp₀_val⟩, _⟩ :=
    existsUnique_laurentExpansion_of_isBinary_sum s₀ hs₀ (by ext a b; simp [s₀])
      (ht.withZeroForm.reindex eI (Equiv.refl K) hr) (eI i)
  let p := LaurentRing.renameEquiv ℤ eI.symm p₀
  have hp_val : s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : F) := by
    have hcomp : s₀.laurentChart.comp (LaurentRing.renameEquiv ℤ eI).toAlgHom = s.laurentChart :=
      LaurentRing.algHom_ext fun a ↦ by
        simp [s₀, LaurentRing.renameEquiv_apply, reindex_monomial, Equiv.symm_apply_apply]
    have h := congrArg s₀.laurentChart ((LaurentRing.renameEquiv ℤ eI).apply_symm_apply p₀)
    rw [LaurentRing.renameEquiv_symm] at h
    rw [← AlgEquiv.toAlgHom_apply (LaurentRing.renameEquiv ℤ eI), ← AlgHom.comp_apply, hcomp]
      at h
    rw [h, hp₀_val]
    simp [reindex_monomial, Equiv.symm_apply_apply]
  exact ⟨p, ⟨renameEquiv_symm_mem_partiallyLaurent eI (fun k ↦ by simpa using hr k) hp₀_part,
    hp_val⟩, fun q ⟨_, hq⟩ ↦ s.laurentChart_injective (hq.trans hp_val.symm)⟩

/-- Every coordinate reached from a binary seed over `ℤ` in a field lies in the initial chart
algebra for every choice of inverted frozen coordinates `S`. -/
theorem Reachable.coordinate_mem_chartAlgebra_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    {t : Seed (CoefficientSystem.trivial ℤ) row 1 F} (ht : s.Reachable t)
    (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : F) ∈ s.chartAlgebra S := by
  obtain ⟨p, ⟨hp_part, hp_val⟩, _⟩ := existsUnique_laurentExpansion_of_isBinary s hs ht i
  rw [← hp_val, laurentChart_mem_chartAlgebra_iff]
  exact LaurentRing.partiallyLaurent_mono Set.subset_union_left hp_part

/-- **The geometric-type Laurent phenomenon** (`Finsupp` form): every coordinate of every seed
reachable from a binary seed over `ℤ` in a field has an integral Laurent expansion with
nonnegative frozen exponents. -/
theorem exists_laurentExpansion_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    {t : Seed (CoefficientSystem.trivial ℤ) row 1 F} (ht : s.Reachable t) (i : I) :
    ∃ f : (I →₀ ℤ) →₀ ℤ,
      (∀ m ∈ f.support, ∀ j ∉ Set.range row, 0 ≤ m j) ∧
        f.sum (fun a r ↦ r • (s.chart.monomial a : F)) =
          (t.chart.monomial (Finsupp.single i 1) : F) := by
  have hmem := Reachable.coordinate_mem_chartAlgebra_of_isBinary s hs ht ∅ i
  obtain ⟨f, ⟨hf_supp, hf_sum⟩, _⟩ := (s.mem_chartAlgebra_iff_existsUnique_expansion ∅).mp hmem
  refine ⟨f, fun m hm j hj ↦ ?_, hf_sum⟩
  exact (mem_chartExponents ∅).mp (hf_supp hm) j hj (Set.notMem_empty _)

/-- For a geometric binary seed over `ℤ` in a field, every cluster algebra `A_S` is contained
in the upper cluster algebra `U_S`. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  intro t ht _ hx
  obtain ⟨v, hv, k, rfl⟩ := mem_clusterVariables_iff.mp hx
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  have ht_bin : t.state.IsBinary := by
    have hs_eq : s.state = ExchangeData.binary s.state.exchange :=
      ExchangeData.ext (ExchangeData.binary_exchange _).symm
        (funext fun k ↦ (hs.apply k).trans (ExchangeData.binary_polynomial _ k).symm)
    rw [hw.state_eq, hs_eq,
      ExchangeData.mutationWord_binary (CoefficientSystem.isNormalized_trivial _)]
    exact ExchangeData.isBinary_binary _
  exact Reachable.coordinate_mem_chartAlgebra_of_isBinary t ht_bin (ht.symm.trans hv) S (row k)

end GeometricBinary

end Seed

end TauCeti
