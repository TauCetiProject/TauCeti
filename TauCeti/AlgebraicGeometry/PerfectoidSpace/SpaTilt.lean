/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Valuation
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Perturbation
import TauCeti.RingTheory.Perfectoid.Integral.Approximation
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Basic
import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The tilting map on adic spectra

Let `B` be a complete Hausdorff uniform Tate ring in which `p` is topologically nilpotent, and
assume its tilt `B♭ = uniformTilt p B` is a Tate ring (which holds whenever `B` is a perfectoid
Tate ring, or more generally receives a continuous homomorphism from a perfectoid Tate ring).
Given a Huber pair `P = (B, B⁺)` with tilted pair `P♭ = (B♭, B♭⁺)`, a point `x ∈ Spa(B, B⁺)`
represented by a continuous valuation `v_x` pulls back along the multiplicative sharp map
`♯ : B♭ → B` (`x ↦ x⁽⁰⁾`) to a continuous valuation `v_x ∘ ♯` (`Valuation.uniformTilt`) on
`B♭` taking values `≤ 1` on `B♭⁺`.

This defines the *tilting map* `spaTilt P : spa P.plus → spa (P.tilt (p := p)).plus`, which:

* is characterized by `(spaTilt P x)(f) ≤ (spaTilt P x)(g) ↔ x(f♯) ≤ x(g♯)`;
* gives the tilted point `x♭ = spaTilt P x` with support ideal `♯ ⁻¹' supp(x)`;
* pulls back rational subsets `R(T / s)` of `Spa(B♭, B♭⁺)` to `R(T♯ / s♯)` on `Spa(B, B⁺)` and
  preserves the rational family `spaRationalFamily` and `spaRationalOpens`;
* is continuous, and functorial in morphisms of Huber pairs;
* for a perfect ring `B` of characteristic `p`, agrees with `(Pair.tiltPairHomOfCharP P).spaComap`
  and has two-sided inverse `(Pair.tiltPairHomOfCharPSymm P).spaComap`;
* for a perfectoid Tate ring `B`, is a topological embedding, and the rational subsets of
  `Spa(B, B⁺)` are exactly the preimages of the rational subsets of `Spa(B♭, B♭⁺)`.

The last point rests on the approximation lemma: up to an error that is small at every point of
`Spa(B, B⁺)` at once, an element of `B⁺` is of the form `b♯` with `b ∈ B♭⁺`. Hence the numerators
and the denominator of a rational subset can be replaced by elements in the image of `♯`.

## Main definitions

* `TauCeti.PerfectoidSpace.spaTilt`: the continuous tilting map `spa P.plus → spa (P.tilt).plus`.

## Main results

* `TauCeti.PerfectoidSpace.spaTilt_val`: underlying valuation-spectrum point via
  `Valuation.uniformTilt`.
* `TauCeti.PerfectoidSpace.spaTilt_vle_iff`, `TauCeti.PerfectoidSpace.spaTilt_vlt_iff`:
  valuative comparisons at `spaTilt P x` are comparisons at `x` after applying `♯`.
* `TauCeti.PerfectoidSpace.mem_supp_spaTilt_iff`, `TauCeti.PerfectoidSpace.supp_spaTilt`:
  support of the tilted point.
* `TauCeti.PerfectoidSpace.spaTilt_eq_of_vle_iff`: uniqueness of `spaTilt P x` from its
  valuative relation on sharp images.
* `TauCeti.PerfectoidSpace.continuous_spaTilt`: continuity of `spaTilt P`.
* `TauCeti.PerfectoidSpace.spaTilt_preimage_rationalSubset`,
  `TauCeti.PerfectoidSpace.comap_spaTilt_spaBasicOpen`,
  `TauCeti.PerfectoidSpace.spaTilt_preimage_mem_spaRationalFamily`,
  `TauCeti.PerfectoidSpace.comap_spaTilt_mem_spaRationalOpens`: preimages of rational subsets and
  rational opens.
* `TauCeti.PerfectoidSpace.spaTilt_spaComap`, `TauCeti.PerfectoidSpace.spaTilt_comp_spaComap`:
  naturality for morphisms of Huber pairs.
* `TauCeti.PerfectoidSpace.spaTilt_eq_spaComap_tiltPairHomOfCharP`,
  `TauCeti.PerfectoidSpace.spaComap_tiltPairHomOfCharPSymm_spaTilt`,
  `TauCeti.PerfectoidSpace.spaComap_tiltPairHomOfCharPSymm_comp_spaTilt`,
  `TauCeti.PerfectoidSpace.spaTilt_spaComap_tiltPairHomOfCharPSymm`,
  `TauCeti.PerfectoidSpace.spaTilt_comp_spaComap_tiltPairHomOfCharPSymm`: for a perfect ring `B`
  of characteristic `p`, `spaTilt` agrees with `(Pair.tiltPairHomOfCharP P).spaComap` and is
  mutually inverse to `(Pair.tiltPairHomOfCharPSymm P).spaComap`.
* `TauCeti.PerfectoidSpace.exists_forall_valuation_sub_coeff_zero_le`: the approximation lemma on
  `Spa(B, B⁺)`, for an arbitrary element of a perfectoid Tate ring `B`, with
  `TauCeti.PerfectoidSpace.exists_mem_tilt_plus_forall_valuation_sub_coeff_zero_le` and
  `TauCeti.PerfectoidSpace.exists_forall_valuation_sub_coeff_zero_lt_max` for elements of `B⁺`.
* `TauCeti.PerfectoidSpace.exists_rationalSubset_insert_image_coeff_zero_eq`: in a rational subset
  with a unit `c` among its numerators, the other numerators and the denominator can be replaced
  by elements in the image of `♯`, keeping `c`;
  `TauCeti.PerfectoidSpace.exists_rationalSubset_pair_coeff_zero_eq` is the case of one other
  numerator.
* `TauCeti.PerfectoidSpace.exists_spaTilt_preimage_rationalSubset_eq`,
  `TauCeti.PerfectoidSpace.image_preimage_spaTilt_spaRationalFamily`: for a perfectoid Tate ring
  `B`, every rational subset of `Spa(B, B⁺)` is the preimage of a rational subset of `Spa(B♭, B♭⁺)`.
* `TauCeti.PerfectoidSpace.isEmbedding_spaTilt`: for a perfectoid Tate ring `B`, `spaTilt P` is a
  topological embedding.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, Theorem 6.3 and proof,
  Corollary 6.7.
* P. Scholze, *Étale cohomology of diamonds*, §3, Theorem 3.12.
* K. S. Kedlaya, *Nonarchimedean geometry of Witt vectors and the tilting equivalence*, Arizona
  Winter School 2017, Lemma 2.6.12.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*, §3.2,
  Lemma 3.2.7.
-/

public section

open Filter Topology TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace TauCeti.PerfectoidSpace

section TiltMap

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]

/-- **The tilting map on adic spectra** `Spa(B, B⁺) → Spa(B♭, B♭⁺)`: sends a point `x` to the
point `x♭` whose underlying valuation is `v_x ∘ ♯` (Scholze, *Perfectoid spaces*, Theorem 6.3;
Kedlaya, *AWS 2017*, Lemma 2.6.12). -/
noncomputable def spaTilt (P : Pair B) (x : spa P.plus) : spa (P.tilt (p := p)).plus :=
  ⟨ofValuation (x.val.valuation.uniformTilt
      ((isContinuous_def x.val).mp ((mem_spa_iff P.plus x.val).mp x.property).1)),
    (mem_spa_iff _ _).mpr
      ⟨(isContinuous_ofValuation_iff _).mpr
          (x.val.valuation.isContinuous_uniformTilt
            ((isContinuous_def x.val).mp ((mem_spa_iff P.plus x.val).mp x.property).1)),
        fun a ha ↦ by
          rw [vle_ofValuation, Valuation.uniformTilt_apply, Valuation.uniformTilt_apply,
            valuation_le_iff, map_one]
          rw [Pair.tilt_plus] at ha
          exact ((mem_spa_iff P.plus x.val).mp x.property).2 _
            (uniformTilt.mem_plusSubring_iff_coeff_zero.mp ha)⟩⟩

/-- The underlying valuation-spectrum point of `spaTilt P x` is represented by
`Valuation.uniformTilt` applied to a representative valuation of `x`. -/
theorem spaTilt_val (P : Pair B) (x : spa P.plus) :
    (spaTilt (p := p) P x).val =
      ofValuation (x.val.valuation.uniformTilt
        ((isContinuous_def x.val).mp ((mem_spa_iff P.plus x.val).mp x.property).1)) :=
  (rfl)

/-- **Characterisation of `spaTilt`**: `(spaTilt P x)(f) ≤ (spaTilt P x)(g)` iff `x(f♯) ≤ x(g♯)`. -/
@[simp]
theorem spaTilt_vle_iff (P : Pair B) (x : spa P.plus) (f g : uniformTilt p B) :
    (spaTilt (p := p) P x).val.toValuativeRel.vle f g ↔
      x.val.toValuativeRel.vle (uniformTilt.coeff p B 0 f) (uniformTilt.coeff p B 0 g) := by
  rw [spaTilt_val, vle_ofValuation, Valuation.uniformTilt_apply, Valuation.uniformTilt_apply]
  exact valuation_le_iff x.val _ _

/-- **Strict comparison under `spaTilt`**: `(spaTilt P x)(f) < (spaTilt P x)(g)` iff
`x(f♯) < x(g♯)`. -/
@[simp]
theorem spaTilt_vlt_iff (P : Pair B) (x : spa P.plus) (f g : uniformTilt p B) :
    (spaTilt (p := p) P x).val.toValuativeRel.vlt f g ↔
      x.val.toValuativeRel.vlt (uniformTilt.coeff p B 0 f) (uniformTilt.coeff p B 0 g) :=
  not_congr (spaTilt_vle_iff P x g f)

/-- Membership in the support of `x♭`: `f ∈ supp(x♭) ↔ f♯ ∈ supp(x)`. -/
theorem mem_supp_spaTilt_iff (P : Pair B) (x : spa P.plus) (f : uniformTilt p B) :
    f ∈ (spaTilt (p := p) P x).val.supp ↔ uniformTilt.coeff p B 0 f ∈ x.val.supp := by
  simp only [mem_supp_iff, spaTilt_vle_iff, uniformTilt.coeff_zero]

/-- The support ideal of `x♭` is the preimage under `♯` of the support ideal of `x`. -/
theorem supp_spaTilt (P : Pair B) (x : spa P.plus) :
    ((spaTilt (p := p) P x).val.supp : Set (uniformTilt p B)) =
      (uniformTilt.coeff p B 0) ⁻¹' (x.val.supp : Set B) := by
  ext f
  simp

/-- Uniqueness of the tilted point: any point of `Spa(B♭, B♭⁺)` whose valuative relation agrees
with `x` on sharp images equals `spaTilt P x`. -/
theorem spaTilt_eq_of_vle_iff (P : Pair B) {x : spa P.plus} {y : spa (P.tilt (p := p)).plus}
    (h : ∀ f g, y.val.toValuativeRel.vle f g ↔
      x.val.toValuativeRel.vle (uniformTilt.coeff p B 0 f) (uniformTilt.coeff p B 0 g)) :
    spaTilt (p := p) P x = y :=
  Subtype.ext (ValuationSpectrum.ext' fun f g ↦ (spaTilt_vle_iff P x f g).trans (h f g).symm)

open scoped Classical in
/-- Preimage of a rational subset under `spaTilt` (Scholze, *Perfectoid spaces*, proof of
Theorem 6.3): `spaTilt⁻¹(R(T / s)) = R(T♯ / s♯)`. -/
theorem spaTilt_preimage_rationalSubset (P : Pair B) (T : Finset (uniformTilt p B))
    (s : uniformTilt p B) :
    spaTilt (p := p) P ⁻¹' (Subtype.val ⁻¹' rationalSubset (P.tilt (p := p)).plus T s) =
      Subtype.val ⁻¹'
        rationalSubset P.plus (T.image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 s) := by
  ext x
  simp only [Set.mem_preimage, mem_rationalSubset_iff, Subtype.coe_prop, true_and,
    Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, spaTilt_vle_iff,
    uniformTilt.coeff_zero]

/-- **Continuity of the tilting map**: `spaTilt P : spa P.plus → spa (P.tilt).plus` is
continuous. -/
@[fun_prop, continuity]
theorem continuous_spaTilt (P : Pair B) : Continuous (spaTilt (p := p) P) := by
  classical
  refine (isTopologicalBasis_spaRationalFamily (P.tilt (p := p)).plus).continuous_iff.mpr ?_
  intro U hU
  obtain ⟨T, s, -, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  rw [spaTilt_preimage_rationalSubset]
  exact isOpen_val_preimage_rationalSubset _ _ _

open scoped Classical in
/-- Preimage of a basic open `spaBasicOpen` under `spaTilt` as an equality in
`TopologicalSpace.Opens`. -/
@[simp]
theorem comap_spaTilt_spaBasicOpen (P : Pair B) (T : Finset (uniformTilt p B))
    (s : uniformTilt p B) :
    TopologicalSpace.Opens.comap ⟨spaTilt (p := p) P, continuous_spaTilt P⟩
        (spaBasicOpen (P.tilt (p := p)).plus T s) =
      spaBasicOpen P.plus (T.image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 s) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
  simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_comap, ContinuousMap.coe_mk,
    mem_spaBasicOpen]
  exact Set.ext_iff.mp (spaTilt_preimage_rationalSubset P T s) x

/-- Rational subsets pull back along `spaTilt P` to rational subsets. -/
theorem spaTilt_preimage_mem_spaRationalFamily (P : Pair B)
    {U : Set (spa (P.tilt (p := p)).plus)}
    (hU : U ∈ spaRationalFamily (P.tilt (p := p)).plus) :
    spaTilt (p := p) P ⁻¹' U ∈ spaRationalFamily P.plus := by
  classical
  obtain ⟨T₀, s₀, hT₀, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  obtain ⟨N, T, s, -, -, hEq⟩ :=
    (P.tilt (p := p)).plus.exists_rationalSubset_eq_insert_pseudoUniformizer_pow
      (P.tilt (p := p)).isRingOfIntegralElements.isOpen hϖ T₀ s₀ hT₀
  rw [hEq, spaTilt_preimage_rationalSubset]
  exact mem_spaRationalFamily_iff.mpr
    ⟨_, _, (insert (ϖ ^ N) T).isOpen_span_image_uniformTilt_coeff_zero_of_exists_isUnit
      ⟨ϖ ^ N, Finset.mem_insert_self _ _, hϖ.isUnit.pow N⟩, rfl⟩

/-- Rational opens pull back along `spaTilt P` to rational opens. -/
theorem comap_spaTilt_mem_spaRationalOpens (P : Pair B)
    {U : TopologicalSpace.Opens (spa (P.tilt (p := p)).plus)}
    (hU : U ∈ spaRationalOpens (P.tilt (p := p)).plus) :
    TopologicalSpace.Opens.comap ⟨spaTilt (p := p) P, continuous_spaTilt P⟩ U ∈
      spaRationalOpens P.plus :=
  mem_spaRationalOpens.mpr (spaTilt_preimage_mem_spaRationalFamily P (mem_spaRationalOpens.mp hU))

section Perfectoid

variable [IsPerfectoidTateRing p B]

/-- **The approximation lemma on `Spa(B, B⁺)` for elements of `B⁺`** (Scholze, *Perfectoid spaces*,
Corollary 6.7 (i)). Let `B` be a perfectoid Tate ring, `a ∈ B⁺` and `c` a unit of `B`. There is
`b ∈ B♭⁺` with `x(a - b♯) ≤ x(p) · max(x(b♯), x(c))` at every point `x` of `Spa(B, B⁺)`. -/
theorem exists_mem_tilt_plus_forall_valuation_sub_coeff_zero_le (P : Pair B) {a c : B}
    (ha : a ∈ P.plus) (hc : IsUnit c) :
    ∃ b ∈ (P.tilt (p := p)).plus, ∀ x ∈ spa P.plus,
      x.valuation (a - uniformTilt.coeff p B 0 b) ≤
        x.valuation p * max (x.valuation (uniformTilt.coeff p B 0 b)) (x.valuation c) := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨0, zero_mem _, fun x _ ↦ ?_⟩
    have h : x.valuation 1 = 0 := by rw [Subsingleton.elim (1 : B) 0, map_zero]
    exact absurd (x.valuation.map_one.symm.trans h) one_ne_zero
  have hp : IsTopologicallyNilpotent (p : B) := Fact.out
  -- `c` divides a power of `p` in `B⁺`
  obtain ⟨c', hc'⟩ := hc.exists_left_inv
  obtain ⟨m, hm⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hp
    (P.isRingOfIntegralElements.isOpen.mem_nhds P.plus.zero_mem) c'
  obtain ⟨b, hb⟩ :=
    IsIntegralPerfectoid.exists_valuation_sub_untilt_le (p := p) (⟨a, ha⟩ : P.plus) m
  refine ⟨(Pair.tiltPlusEquivPreTilt p P).symm b, SetLike.coe_mem _, fun x hx ↦ ?_⟩
  rw [← Pair.untilt_tiltPlusEquivPreTilt, RingEquiv.apply_symm_apply]
  have hv : x.valuation.IsContinuous := (isContinuous_def x).mp ((mem_spa_iff _ _).mp hx).1
  have hle (y : P.plus) : x.valuation y ≤ 1 := valuation_le_one_of_mem_spa hx y.property
  have happrox := hb _ (x.valuation.comap P.plus.subtype) (fun y hy ↦ by
    obtain ⟨n, hn⟩ := hp.exists_pow_mem_of_mem_nhds
      ((Valuation.isContinuous_def.mp hv y).mem_nhds (by
        rw [Set.mem_ofPred_eq, map_zero]
        exact pos_iff_ne_zero.mpr hy))
    refine ⟨n, fun z ↦ ?_⟩
    calc x.valuation.comap P.plus.subtype ((p : P.plus) ^ n * z)
        = x.valuation ((p : B) ^ n) * x.valuation z := by simp
      _ ≤ x.valuation ((p : B) ^ n) := mul_le_of_le_one_right' (hle z)
      _ < x.valuation y := hn) hle
  have hpc : x.valuation p ^ m ≤ x.valuation c := by
    have hpow : (p : B) ^ m = c * (c' * (p : B) ^ m) := by linear_combination -(p : B) ^ m * hc'
    rw [← map_pow, hpow, map_mul]
    exact mul_le_of_le_one_right' (hle ⟨_, hm⟩)
  calc x.valuation (a - b.untilt)
      ≤ x.valuation p * max (x.valuation b.untilt) (x.valuation p ^ m) := by
        simpa only [Valuation.comap_apply, Subring.subtype_apply, AddSubgroupClass.coe_sub,
          Subring.coe_natCast] using happrox
    _ ≤ x.valuation p * max (x.valuation b.untilt) (x.valuation c) := by gcongr

/-- **The approximation lemma on `Spa(B, B⁺)`** (Scholze, *Perfectoid spaces*, Corollary 6.7 (i)).
Let `B` be a perfectoid Tate ring, `a ∈ B⁺` and `c` a unit of `B`, for instance a power of a
pseudouniformiser. There is `b ∈ B♭⁺` with `x(a - b♯) < max(x(b♯), x(c))` at every point `x` of
`Spa(B, B⁺)`. -/
theorem exists_forall_valuation_sub_coeff_zero_lt_max (P : Pair B) {a c : B} (ha : a ∈ P.plus)
    (hc : IsUnit c) :
    ∃ b ∈ (P.tilt (p := p)).plus, ∀ x ∈ spa P.plus,
      x.valuation (a - uniformTilt.coeff p B 0 b) <
        max (x.valuation (uniformTilt.coeff p B 0 b)) (x.valuation c) := by
  obtain ⟨b, hb, h⟩ := exists_mem_tilt_plus_forall_valuation_sub_coeff_zero_le (p := p) P ha hc
  refine ⟨b, hb, fun x hx ↦ (h x hx).trans_lt ?_⟩
  have hv : x.valuation.IsContinuous := (isContinuous_def x).mp ((mem_spa_iff _ _).mp hx).1
  exact hv.map_mul_max_lt_of_isTopologicallyNilpotent Fact.out (hc.map _).ne_zero _

omit [IsTateRing (uniformTilt p B)] in
/-- **The approximation lemma on `Spa(B, B⁺)`** (Scholze, *Perfectoid spaces*, Corollary 6.7 (i);
Kedlaya–Liu, *Relative p-adic Hodge theory II*, Lemma 3.2.7). Let `B` be a perfectoid Tate ring,
`a ∈ B` and `c` a unit of `B`, for instance a power of a pseudouniformiser. There is `b ∈ B♭` with
`x(a - b♯) ≤ x(p) · max(x(a), x(c))` and `max(x(b♯), x(c)) = max(x(a), x(c))` at every point `x` of
`Spa(B, B⁺)`. -/
theorem exists_forall_valuation_sub_coeff_zero_le (P : Pair B) (a : B) {c : B} (hc : IsUnit c) :
    ∃ b : uniformTilt p B, ∀ x ∈ spa P.plus,
      x.valuation (a - uniformTilt.coeff p B 0 b) ≤
          x.valuation p * max (x.valuation a) (x.valuation c) ∧
        max (x.valuation (uniformTilt.coeff p B 0 b)) (x.valuation c) =
          max (x.valuation a) (x.valuation c) := by
  have : IsTateRing (uniformTilt p B) :=
    (RingHom.id B).isTateRing_uniformTilt (p := p) continuous_id
  -- scale `a` into `B⁺` by a power of `ϖ♯`, for a pseudouniformiser `ϖ` of `B♭`
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  have hϖ' := uniformTilt.isPseudoUniformizer_iff_coeff_zero.mp hϖ
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ'.isTopologicallyNilpotent
    (P.isRingOfIntegralElements.isOpen.mem_nhds P.plus.zero_mem) a
  obtain ⟨b, -, hb⟩ := exists_mem_tilt_plus_forall_valuation_sub_coeff_zero_le (p := p) P hn
    (hc.mul (hϖ'.isUnit.pow n))
  obtain ⟨w, hw⟩ := (hϖ.isUnit.pow n).exists_left_inv
  have hbw : uniformTilt.coeff p B 0 b =
      uniformTilt.coeff p B 0 (b * w) * uniformTilt.coeff p B 0 ϖ ^ n := by
    rw [← map_pow, ← map_mul, mul_assoc, hw, mul_one]
  refine ⟨b * w, fun x hx ↦ ?_⟩
  have h : x.valuation (a - uniformTilt.coeff p B 0 (b * w)) ≤ x.valuation p *
      max (x.valuation (uniformTilt.coeff p B 0 (b * w))) (x.valuation c) := by
    have hpos := pos_iff_ne_zero.mpr ((hϖ'.isUnit.pow n).map x.valuation).ne_zero
    refine le_of_mul_le_mul_right ?_ hpos
    rw [mul_assoc, ← max_mul_mul_right, ← map_mul, ← map_mul, ← map_mul, sub_mul, ← hbw]
    exact hb x hx
  have hv : x.valuation.IsContinuous := (isContinuous_def x).mp ((mem_spa_iff _ _).mp hx).1
  have hlt := h.trans_lt
    (hv.map_mul_max_lt_of_isTopologicallyNilpotent Fact.out (hc.map _).ne_zero _)
  have hmax : max (x.valuation (uniformTilt.coeff p B 0 (b * w))) (x.valuation c) =
      max (x.valuation a) (x.valuation c) := eq_of_forall_ge_iff fun d ↦ by
    rw [max_le_iff, max_le_iff]
    exact and_congr_left fun hd ↦ (x.valuation.map_le_iff_of_sub_lt_max hlt hd).symm
  exact ⟨hmax ▸ h, hmax⟩

open scoped Classical in
omit [IsTateRing (uniformTilt p B)] in
/-- **The non-unit data of a rational subset `R((T ∪ {c}) / s)`, `c` a unit, can be replaced by
sharps** (Scholze, *Perfectoid spaces*, Corollary 6.7). Let `B` be a perfectoid Tate ring and `c` a
unit of `B`. There is a map `g : B → B♭` with `R((g(T)♯ ∪ {c}) / g(s)♯) = R((T ∪ {c}) / s)` in
`Spa(B, B⁺)` for every finite set `T ⊆ B` and every `s ∈ B`. -/
theorem exists_rationalSubset_insert_image_coeff_zero_eq (P : Pair B) {c : B} (hc : IsUnit c) :
    ∃ g : B → uniformTilt p B, ∀ (T : Finset B) (s : B),
      rationalSubset P.plus (insert c (T.image (uniformTilt.coeff p B 0 ∘ g)))
          (uniformTilt.coeff p B 0 (g s)) =
        rationalSubset P.plus (insert c T) s := by
  choose g hg using fun a : B ↦ exists_forall_valuation_sub_coeff_zero_le (p := p) P a hc
  refine ⟨g, fun T s ↦ rationalSubset_insert_image_eq_of_valuation_sub_lt_max P.plus T s c
    (uniformTilt.coeff p B 0 ∘ g) fun x hx a _ ↦ ?_⟩
  obtain ⟨hle, hmax⟩ := hg a x hx
  have hv : x.valuation.IsContinuous := (isContinuous_def x).mp ((mem_spa_iff _ _).mp hx).1
  rw [Function.comp_apply, hmax]
  exact hle.trans_lt
    (hv.map_mul_max_lt_of_isTopologicallyNilpotent Fact.out (hc.map _).ne_zero _)

open scoped Classical in
omit [IsTateRing (uniformTilt p B)] in
/-- **`R({c, f} / h) = R({c, a♯} / b♯)` for a unit `c`** (Scholze, *Perfectoid spaces*,
Corollary 6.7). Let `B` be a perfectoid Tate ring, `f, h ∈ B` and `c` a unit of `B`. There are
`a, b ∈ B♭` such that `x(f) ≤ x(h)` and `x(c) ≤ x(h)` hold at a point `x` of `Spa(B, B⁺)` if and
only if `x(a♯) ≤ x(b♯)` and `x(c) ≤ x(b♯)` hold there. -/
theorem exists_rationalSubset_pair_coeff_zero_eq (P : Pair B) (f h : B) {c : B} (hc : IsUnit c) :
    ∃ a b : uniformTilt p B,
      rationalSubset P.plus {c, uniformTilt.coeff p B 0 a} (uniformTilt.coeff p B 0 b) =
        rationalSubset P.plus {c, f} h := by
  obtain ⟨g, hg⟩ := exists_rationalSubset_insert_image_coeff_zero_eq (p := p) P hc
  exact ⟨g f, g h, by simpa only [Finset.image_singleton, Function.comp_apply] using hg {f} h⟩

open scoped Classical in
/-- **Every rational subset of `Spa(B, B⁺)` is the preimage of a rational subset of
`Spa(B♭, B♭⁺)`**, for a perfectoid Tate ring `B` (Scholze, *Perfectoid spaces*, proof of
Theorem 6.3). For a pseudouniformiser `ϖ` of `B♭`, the rational subset of the tilt can be presented
as `R((T ∪ {ϖ ^ N}) / s)` with `T ⊆ B♭⁺` and `ϖ ^ N, s ∈ B♭⁺`; by
`TauCeti.PerfectoidSpace.spaTilt_preimage_rationalSubset` the given subset is then
`R((T♯ ∪ {(ϖ♯) ^ N}) / s♯)`. -/
theorem exists_spaTilt_preimage_rationalSubset_eq (P : Pair B) {ϖ : uniformTilt p B}
    (hϖ : IsPseudoUniformizer ϖ) {T₀ : Finset B} (s₀ : B)
    (hT₀ : IsOpen (Ideal.span (T₀ : Set B) : Set B)) :
    ∃ (T : Finset (uniformTilt p B)) (s : uniformTilt p B) (N : ℕ),
      (T : Set (uniformTilt p B)) ⊆ (P.tilt (p := p)).plus ∧ ϖ ^ N ∈ (P.tilt (p := p)).plus ∧
      s ∈ (P.tilt (p := p)).plus ∧
      spaTilt (p := p) P ⁻¹'
          (Subtype.val ⁻¹' rationalSubset (P.tilt (p := p)).plus (insert (ϖ ^ N) T) s) =
        Subtype.val ⁻¹' rationalSubset P.plus T₀ s₀ := by
  have hϖ' := uniformTilt.isPseudoUniformizer_iff_coeff_zero.mp hϖ
  obtain ⟨N, T, s, hT, hs, hU⟩ :=
    P.plus.exists_rationalSubset_eq_insert_pseudoUniformizer_pow
      P.isRingOfIntegralElements.isOpen hϖ' T₀ s₀ hT₀
  choose! g hg hgv using fun (a : B) (ha : a ∈ P.plus) ↦
    exists_forall_valuation_sub_coeff_zero_lt_max (p := p) P ha (hϖ'.isUnit.pow N)
  refine ⟨T.image g, g s, N, ?_, ?_, hg s hs, ?_⟩
  · rw [Finset.coe_image, Set.image_subset_iff]
    exact fun t ht ↦ hg t (hT t (Finset.mem_insert_of_mem ht))
  · rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero, map_pow]
    exact hT _ (Finset.mem_insert_self _ _)
  · rw [spaTilt_preimage_rationalSubset, Finset.image_insert, Finset.image_image, map_pow, hU]
    refine congrArg (Subtype.val ⁻¹' ·) ?_
    refine rationalSubset_insert_image_eq_of_valuation_sub_lt_max P.plus T s _
      (uniformTilt.coeff p B 0 ∘ g) fun v hv a ha ↦ hgv a ?_ v hv
    obtain rfl | ha := Finset.mem_insert.mp ha
    · exact hs
    · exact hT a (Finset.mem_insert_of_mem ha)

/-- **The rational subsets of `Spa(B, B⁺)` are exactly the preimages of the rational subsets of
`Spa(B♭, B♭⁺)`** under the tilting map, for a perfectoid Tate ring `B`. -/
theorem image_preimage_spaTilt_spaRationalFamily (P : Pair B) :
    Set.preimage (spaTilt (p := p) P) '' spaRationalFamily (P.tilt (p := p)).plus =
      spaRationalFamily P.plus := by
  classical
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun V hV ↦ spaTilt_preimage_mem_spaRationalFamily P hV)
    fun U hU ↦ ?_
  obtain ⟨T₀, s₀, hT₀, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  obtain ⟨T, s, N, -, -, -, hU⟩ := exists_spaTilt_preimage_rationalSubset_eq P hϖ s₀ hT₀
  exact ⟨_, val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit_mem _
    (Finset.mem_insert_self (ϖ ^ N) T) (hϖ.isUnit.pow N), hU⟩

/-- **The tilting map is a topological embedding** for a perfectoid Tate ring `B`: the topology of
`Spa(B, B⁺)` is induced from `Spa(B♭, B♭⁺)`, and a point of `Spa(B, B⁺)` is determined by its
tilt. -/
theorem isEmbedding_spaTilt (P : Pair B) : IsEmbedding (spaTilt (p := p) P) := by
  refine IsInducing.isEmbedding ⟨?_⟩
  rw [(isTopologicalBasis_spaRationalFamily (P.tilt (p := p)).plus).eq_generateFrom,
    induced_generateFrom_eq, image_preimage_spaTilt_spaRationalFamily]
  exact (isTopologicalBasis_spaRationalFamily P.plus).eq_generateFrom

end Perfectoid

end TiltMap

section Naturality

variable {p : ℕ} [Fact p.Prime] {B C : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsTateRing C]
  [CompleteSpace C] [T2Space C] [IsUniform C] [Fact (IsTopologicallyNilpotent (p : C))]
  [IsTateRing (uniformTilt p C)]

/-- **Naturality of `spaTilt`**, pointwise: for a morphism `φ : P → Q` of Huber pairs,
`spaTilt P (φ.spaComap x) = φ♭.spaComap (spaTilt Q x)`. -/
@[simp]
theorem spaTilt_spaComap {P : Pair B} {Q : Pair C} (φ : Pair.Hom P Q) (x : spa Q.plus) :
    spaTilt (p := p) P (φ.spaComap x) = (φ.tilt (p := p)).spaComap (spaTilt (p := p) Q x) := by
  refine spaTilt_eq_of_vle_iff (p := p) P fun f g ↦ ?_
  rw [Pair.Hom.spaComap_val, Pair.Hom.spaComap_val]
  simp

/-- **Naturality of `spaTilt`**: `spaTilt P ∘ φ.spaComap = φ♭.spaComap ∘ spaTilt Q`. -/
theorem spaTilt_comp_spaComap {P : Pair B} {Q : Pair C} (φ : Pair.Hom P Q) :
    spaTilt (p := p) P ∘ φ.spaComap = (φ.tilt (p := p)).spaComap ∘ spaTilt (p := p) Q :=
  funext (spaTilt_spaComap φ)

end Naturality

section CharP

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [CharP B p] [PerfectRing B p]
  [IsTateRing (uniformTilt p B)]

/-- **For a perfect ring `B` of characteristic `p`, `spaTilt` is the pullback along
`uniformTilt.equivOfCharP`**: specifically `spaTilt P = (Pair.tiltPairHomOfCharP P).spaComap`. -/
theorem spaTilt_eq_spaComap_tiltPairHomOfCharP (P : Pair B) :
    spaTilt (p := p) P = (Pair.tiltPairHomOfCharP (p := p) P).spaComap := by
  funext x
  refine spaTilt_eq_of_vle_iff (p := p) P fun f g ↦ ?_
  rw [Pair.Hom.spaComap_val]
  simp

/-- For a perfect ring `B` of characteristic `p`, pullback along
`Pair.tiltPairHomOfCharPSymm` is left inverse to `spaTilt`, pointwise. -/
@[simp]
theorem spaComap_tiltPairHomOfCharPSymm_spaTilt (P : Pair B) (x : spa P.plus) :
    (Pair.tiltPairHomOfCharPSymm (p := p) P).spaComap (spaTilt (p := p) P x) = x := by
  apply Subtype.ext
  apply ValuationSpectrum.ext'
  intro f g
  rw [Pair.Hom.spaComap_val]
  simp

/-- For a perfect ring `B` of characteristic `p`, pullback along
`Pair.tiltPairHomOfCharPSymm` is left inverse to `spaTilt`. -/
@[simp]
theorem spaComap_tiltPairHomOfCharPSymm_comp_spaTilt (P : Pair B) :
    (Pair.tiltPairHomOfCharPSymm (p := p) P).spaComap ∘ spaTilt (p := p) P = id :=
  funext (spaComap_tiltPairHomOfCharPSymm_spaTilt P)

/-- For a perfect ring `B` of characteristic `p`, pullback along
`Pair.tiltPairHomOfCharPSymm` is right inverse to `spaTilt`, pointwise. -/
@[simp]
theorem spaTilt_spaComap_tiltPairHomOfCharPSymm (P : Pair B) (y : spa (P.tilt (p := p)).plus) :
    spaTilt (p := p) P ((Pair.tiltPairHomOfCharPSymm (p := p) P).spaComap y) = y := by
  refine spaTilt_eq_of_vle_iff (p := p) P fun f g ↦ ?_
  rw [Pair.Hom.spaComap_val]
  simp

/-- For a perfect ring `B` of characteristic `p`, pullback along
`Pair.tiltPairHomOfCharPSymm` is right inverse to `spaTilt`. -/
@[simp]
theorem spaTilt_comp_spaComap_tiltPairHomOfCharPSymm (P : Pair B) :
    spaTilt (p := p) P ∘ (Pair.tiltPairHomOfCharPSymm (p := p) P).spaComap = id :=
  funext (spaTilt_spaComap_tiltPairHomOfCharPSymm P)

end CharP

end TauCeti.PerfectoidSpace
