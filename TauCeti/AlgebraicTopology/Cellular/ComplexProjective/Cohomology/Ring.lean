/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Pow
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Gysin
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism

/-!
# The cohomology ring of complex projective space

Let `K` be a commutative ring. The cohomology of `CPⁿ` with coefficients in `K` is `K` in the
degrees `0, 2, …, 2n` and zero otherwise
(`TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf`,
`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd`), so all of it lies in the even
cohomology ring `⨁ i, H²ⁱ(CPⁿ; K)` (`TopCat.evenSingularCohomologyGCommRing`), a commutative
`K`-algebra graded by `i`. This file computes its products: for every class `c` spanning
`H²(CPⁿ; K)` (one exists: `TauCeti.ComplexProjectiveSpace.exists_span_singleton_eq_top`), the cup
power `cⁱ` is a basis of `H²ⁱ(CPⁿ; K)` for `i ≤ n`
(`TauCeti.ComplexProjectiveSpace.span_of_one_pow_apply_eq_top`,
`TauCeti.ComplexProjectiveSpace.injective_smul_of_one_pow_apply`), and `cⁿ⁺¹ = 0`. So the
cohomology ring is a truncated polynomial ring (Hatcher, Theorem 3.12):

`H*(CPⁿ; K) ≅ K[X] / (X ^ (n + 1))`,  `X ↦ c`

(`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`). With `K = ℤ` this is
`ℤ[c] / (cⁿ⁺¹)`; the finite models `BTₙ = (CPⁿ)^ι` of the classifying space of a torus are
products of these spaces.

## The argument

The products come from the **Gysin sequence** of the Hopf line `L = S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ`, a
complex line bundle whose unit sphere bundle is the Hopf sphere: `x ↦ [x, 1]` is a homeomorphism
`S²ⁿ⁺¹ ≃ S(L)` over the Hopf projection
(`TauCeti.ComplexProjectiveSpace.hopfLineSphereBundleHomeomorph`). The complex orientation of `L`
gives a Thom class `u` with coefficients in `K`
(`TauCeti.VectorBundleOrientation.exists_isThomClass`), whose Thom map is bijective because `CPⁿ`
is compact (`TauCeti.bijective_thomMap_of_compactSpace`). For its Euler class `e ∈ H²(CPⁿ; K)`
the Gysin sequence (`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj`)

`H²ⁱ(CPⁿ; K) ⟶ H²ⁱ⁺²(CPⁿ; K) ⟶ H²ⁱ⁺²(S²ⁿ⁺¹; K)`,  `a ↦ a ⌣ e`,

is exact, and the last group vanishes, since a sphere of odd dimension has no cohomology in
positive even degrees. So `a ↦ a ⌣ e` is onto `H²ⁱ⁺²(CPⁿ; K)` for every `i`. Starting from the
unit class, which spans `H⁰` of the path-connected space `CPⁿ`, every class of degree `2i` is a
multiple of `eⁱ`. A class `c` spanning `H²(CPⁿ; K)` is a multiple of `e` and conversely, so the
powers of `c` span as well. Since `H²ⁱ(CPⁿ; K) ≅ K` for `i ≤ n`, a spanning class there is a basis.
Above the dimension the cohomology vanishes, so `cⁿ⁺¹ = 0`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.12 (the cohomology ring of `CPⁿ`) and Section 4.D (the Gysin sequence).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Metric Module MonoidalCategory MulOpposite Polynomial
open scoped DirectSum

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

local notation "Sph" => sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

/-- The class `[q, v]` of a point `q` of the fibre of the Hopf projection over `b` does not change
when `q` is read as a point of the fibre over its own image `[q]`. -/
private theorem totalSpaceMk_mk_val {b : ComplexProjectiveSpace n} (q : MapFiber (mk n) b) (v : ℂ) :
    (TotalSpace.mk' ℂ (mk n q.val)
        (AssociatedBundle.mk Circle (⟨q.val, rfl⟩ : MapFiber (mk n) (mk n q.val)) v) :
      TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)) =
      TotalSpace.mk' ℂ b (AssociatedBundle.mk Circle q v) := by
  obtain ⟨q, rfl⟩ := q
  rfl

variable (n) in
/-- The map `x ↦ [x, 1]` from the Hopf sphere to the unit sphere bundle of the Hopf line. -/
private def toHopfLineSphereBundle :
    C(Sph, sphereBundle ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)) where
  toFun x := ⟨TotalSpace.mk' ℂ (mk n x)
      (AssociatedBundle.mk Circle (⟨x, rfl⟩ : MapFiber (mk n) (mk n x)) (1 : ℂ)), by
    rw [mem_sphereBundle, AssociatedBundle.norm_mk, norm_one]⟩
  continuous_toFun := by
    have h : Continuous fun x : Sph ↦
        (⟨mk n x, ⟨x, rfl⟩⟩ : TotalSpace Circle (MapFiber (mk n))) := by
      simpa only [← MapFiber.totalSpaceHomeomorph_symm_apply] using
        (MapFiber.totalSpaceHomeomorph Circle (mk n)).symm.continuous
    exact (Continuous.totalSpaceMk_associatedBundleMk h continuous_const).subtype_mk _

/-- The map `x ↦ [x, 1]` is a bijection onto the unit sphere bundle of the Hopf line: `[x, 1]`
determines `x`, and every unit vector `[p, c]`, `|c| = 1`, is `[p · c, 1]`. -/
private theorem bijective_toHopfLineSphereBundle :
    Function.Bijective (toHopfLineSphereBundle n) := by
  constructor
  · intro x y hxy
    obtain ⟨g, hg⟩ := AssociatedBundle.totalSpaceMk_mk_eq_iff
      (x := ((⟨mk n x, ⟨x, rfl⟩⟩ : TotalSpace Circle (MapFiber (mk n))), (1 : ℂ)))
      (y := ((⟨mk n y, ⟨y, rfl⟩⟩ : TotalSpace Circle (MapFiber (mk n))), (1 : ℂ))) |>.1
      (congrArg Subtype.val hxy)
    -- The second coordinates give `1 = g⁻¹ • 1`, so `g = 1`, and then the first ones `y = x`.
    obtain rfl : g = 1 := by
      have h := congrArg Prod.snd hg
      simp only [Circle.smul_def] at h
      exact Circle.coe_inj.1 (by simpa using h.symm)
    have h := congrArg (fun z : TotalSpace Circle (MapFiber (mk n)) × ℂ ↦ z.1.snd.val) hg
    simp only [op_one, one_smul] at h
    exact h.symm
  · rintro ⟨⟨b, w⟩, hw⟩
    obtain ⟨p, c, rfl⟩ := AssociatedBundle.exists_mk w
    rw [mem_sphereBundle, AssociatedBundle.norm_mk] at hw
    -- The unit complex number `c` is a point of the circle, and `[p, c] = [p • c, 1]`.
    let g : Circle := (⟨c, mem_sphere_zero_iff_norm.2 hw⟩ : sphere (0 : ℂ) 1)
    refine ⟨(op g • p).val, Subtype.ext ?_⟩
    refine (totalSpaceMk_mk_val (op g • p) 1).trans ?_
    rw [AssociatedBundle.mk_smul, Circle.smul_def]
    simp [g]

variable (n) in
/-- **The unit sphere bundle of the Hopf line is the Hopf sphere**: `x ↦ [x, 1]` is a
homeomorphism from the unit sphere `S²ⁿ⁺¹ ⊆ ℂⁿ⁺¹` onto the unit sphere bundle of the Hopf line
`S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ`, over the Hopf projection. -/
def hopfLineSphereBundleHomeomorph :
    Sph ≃ₜ sphereBundle ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_toHopfLineSphereBundle)
    (toHopfLineSphereBundle n).continuous

/-- The homeomorphism `hopfLineSphereBundleHomeomorph` sends `x` to the class `[x, 1]` over the
point `[x]` of `CPⁿ`. -/
@[simp]
theorem coe_hopfLineSphereBundleHomeomorph_apply (x : Sph) :
    (hopfLineSphereBundleHomeomorph n x :
        TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)) =
      TotalSpace.mk' ℂ (mk n x)
        (AssociatedBundle.mk Circle (⟨x, rfl⟩ : MapFiber (mk n) (mk n x)) (1 : ℂ)) :=
  (rfl)

/-- The unit sphere bundle of the Hopf line, a sphere of dimension `2n + 1`, has no cohomology in
positive even degrees. -/
private theorem isZero_singularCohomology_hopfLineSphereBundle (K : Type) [CommRing K]
    (M : ModuleCat.{0} K) {m : ℕ} (hm : Even m) (hm₀ : m ≠ 0) :
    IsZero (TopCat.singularCohomology (ModuleCat.of K K) K M
      (TopCat.of (sphereBundle ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ))) m) :=
  ContinuousMap.HomotopyEquiv.isZero_singularCohomology_of_sphere_of_ne K M
    (hopfLineSphereBundleHomeomorph n).symm.toHomotopyEquiv (n := 2 * n + 1)
    (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; ring)
    hm₀ (by rintro rfl; exact Nat.not_even_two_mul_add_one n hm)

variable {K : Type} [CommRing K]

local notation "H" K:max n:max i:max => TopCat.singularCohomology (𝟙_ (ModuleCat K)) K
  (𝟙_ (ModuleCat K)) (TopCat.of (ComplexProjectiveSpace n)) (2 * i)

/-- **The Gysin step.** Some class `e ∈ H²(CPⁿ; K)` satisfies `H²ⁱ(CPⁿ; K) ⌣ e = H²⁽ⁱ⁺¹⁾(CPⁿ; K)`
for every `i`. -/
private theorem exists_forall_exists_of_mul_of :
    ∃ e : H K n 1, ∀ (i : ℕ) (y : H K n (i + 1)),
      ∃ a : H K n i, DirectSum.of (fun i ↦ (H K n i : Type)) i a * DirectSum.of _ 1 e =
        DirectSum.of _ (i + 1) y := by
  -- Read the algebraic structure of the fibres through their normed structure, the form in which
  -- the Gysin sequence of the sphere bundle takes it.
  let _ (b : ComplexProjectiveSpace n) :
      AddCommGroup (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) :=
    SeminormedAddCommGroup.toAddCommGroup
  let _ (b : ComplexProjectiveSpace n) :
      Module ℝ (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) := NormedSpace.toModule
  let _ (b : ComplexProjectiveSpace n) :
      Module ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) := NormedSpace.toModule
  -- `e` is the Euler class of a Thom class `u` of the Hopf line. In the Gysin sequence
  -- `H²ⁱ(CPⁿ) ⟶ H²ⁱ⁺²(CPⁿ) ⟶ H²ⁱ⁺²(S²ⁿ⁺¹)` of its sphere bundle, whose first map is `a ↦ a ⌣ e`,
  -- the last group vanishes.
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_isThomClass (F := ℂ)
    (E := AssociatedBundle Circle (MapFiber (mk n)) ℂ)
    (by simp [Complex.finrank_real_complex]) (VectorBundleOrientation.complex ℂ _) K
  have hex := fun i (h : 2 * i + finrank ℝ ℂ = 2 * (i + 1)) ↦
    exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj ℂ
      (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (𝟙_ (ModuleCat.{0} K))
      ContinuousFiberNorm.continuous_norm h u
      (bijective_thomMap_of_compactSpace _ (2 * i) (2 * (i + 1)) h hu).2
  generalize eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) ℂ
    (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u = e at hex
  clear hu u
  -- Read `e`, of degree `finrank ℝ ℂ = 2`, as a class of the degree `2 * 1` of the summand of index
  -- one of the even cohomology ring.
  have hd : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  revert e hex
  generalize finrank ℝ ℂ = d at hd ⊢
  subst hd
  intro e hex
  refine ⟨e, fun i y ↦ ?_⟩
  have hZ := isZero_singularCohomology_hopfLineSphereBundle (n := n) K (𝟙_ (ModuleCat.{0} K))
    (m := 2 * (i + 1)) (even_two_mul _) (by omega)
  have := ModuleCat.isZero_iff_subsingleton.1 hZ
  obtain ⟨a, ha⟩ := (hex i (by omega) y).1 (Subsingleton.elim _ _)
  refine ⟨a, ?_⟩
  rw [TopCat.of_mul_of_evenSingularCohomology, ← ha, LinearMap.flip_apply, unitors_equal]

/-- The powers of the class `e` of `exists_forall_exists_of_mul_of` span every even degree. -/
private theorem exists_forall_span_of_one_pow_apply_eq_top :
    ∃ e : H K n 1, ∀ i, Submodule.span K
      {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 e ^ i) i} = ⊤ := by
  obtain ⟨e, he⟩ := exists_forall_exists_of_mul_of (n := n) (K := K)
  -- Every class of degree `2 i` is `r • eⁱ`, by induction on `i`.
  have key : ∀ i (y : H K n i), ∃ r : K,
      DirectSum.of (fun i ↦ (H K n i : Type)) i y = r • DirectSum.of _ 1 e ^ i := by
    intro i
    induction i with
    | zero =>
      intro y
      obtain ⟨x₀⟩ := (inferInstance : PathConnectedSpace (ComplexProjectiveSpace n)).nonempty
      have h0 := eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ y
      refine ⟨singularCohomologyZeroEval x₀ y, ?_⟩
      rw [pow_zero, TopCat.one_evenSingularCohomology, ← DirectSum.of_smul]
      exact congrArg (DirectSum.of (fun i ↦ (H K n i : Type)) 0) h0
    | succ i ih =>
      intro y
      obtain ⟨a, ha⟩ := he i y
      obtain ⟨r, hr⟩ := ih a
      refine ⟨r, ?_⟩
      rw [← ha, hr, pow_succ, smul_mul_assoc]
  refine ⟨e, fun i ↦ eq_top_iff.2 fun y _ ↦ Submodule.mem_span_singleton.2 ?_⟩
  obtain ⟨r, hr⟩ := key i y
  refine ⟨r, ?_⟩
  rw [← DirectSum.smul_apply, ← hr, DirectSum.of_eq_same]

/-- **`H²(CPⁿ; K)` is generated by a single class.** -/
theorem exists_span_singleton_eq_top : ∃ c : H K n 1, Submodule.span K {c} = ⊤ := by
  obtain ⟨e, he⟩ := exists_forall_span_of_one_pow_apply_eq_top (n := n) (K := K)
  refine ⟨e, ?_⟩
  simpa using he 1

/-- **The powers of a generator of `H²(CPⁿ; K)` span the even cohomology.** If `c` spans
`H²(CPⁿ; K)`, then `cⁱ` spans `H²ⁱ(CPⁿ; K)` for every `i`. -/
theorem span_of_one_pow_apply_eq_top {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (i : ℕ) :
    Submodule.span K {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i} = ⊤ := by
  obtain ⟨e, he⟩ := exists_forall_span_of_one_pow_apply_eq_top (n := n) (K := K)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hc ▸ Submodule.mem_top : e ∈ _)
  refine eq_top_iff.2 ((he i).symm.le.trans (Submodule.span_singleton_le_iff_mem _ _ |>.2 ?_))
  rw [DirectSum.of_smul, _root_.smul_pow, DirectSum.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The cohomology `H²ⁱ(CPⁿ; K)` vanishes above the dimension, for `n < i`. -/
private theorem eq_zero_of_lt {i : ℕ} (hi : n < i) (y : H K n i) : y = 0 :=
  (ModuleCat.isZero_iff_subsingleton.1 (isZero_singularCohomology_of_lt (𝟙_ (ModuleCat K))
    (𝟙_ (ModuleCat K)) (by omega : 2 * n < 2 * i))).elim y 0

/-- **The powers of a generator of `H²(CPⁿ; K)` are free up to the dimension.** If `c` spans
`H²(CPⁿ; K)` and `i ≤ n`, then `r ↦ r • cⁱ` is injective, so `cⁱ` is a basis of
`H²ⁱ(CPⁿ; K) ≅ K`. -/
theorem injective_smul_of_one_pow_apply {c : H K n 1} (hc : Submodule.span K {c} = ⊤) {i : ℕ}
    (hi : i ≤ n) :
    Function.Injective fun r : K ↦ r • (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i := by
  set x := (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i
  let φ := singularCohomologyEquivSelf K (𝟙_ (ModuleCat K)) (n := n) hi
  -- `x` spans `H²ⁱ ≅ K`, so its image `t` spans `K` and is a unit.
  obtain ⟨s, hs⟩ : ∃ s : K, s • φ x = 1 := by
    obtain ⟨y, hy⟩ := φ.surjective (1 : K)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_of_one_pow_apply_eq_top hc i) ▸ Submodule.mem_top : y ∈ _)
    exact ⟨s, (φ.map_smul s x).symm.trans hy⟩
  intro r r' h
  have h' := congrArg (fun y ↦ s • φ y) h
  simp only [map_smul, smul_comm s, hs] at h'
  simpa using h'

/-- **The powers of a generator of `H²(CPⁿ; K)` vanish exactly above the dimension.** For a class
`c` spanning `H²(CPⁿ; K)`, over a nontrivial ring, `cᵈ = 0` in the even cohomology ring exactly
when `n < d`. -/
theorem of_one_pow_eq_zero_iff [Nontrivial K] {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    {d : ℕ} : DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d = 0 ↔ n < d := by
  refine ⟨fun h ↦ not_le.1 fun hd ↦ one_ne_zero (injective_smul_of_one_pow_apply hc hd ?_),
    fun hd ↦ ?_⟩
  · simp [h]
  · rw [DirectSum.of_one_pow_eq_of_apply,
      eq_zero_of_lt hd ((DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d) d), map_zero]

/-- The polynomials in a generator `c` of `H²(CPⁿ; K)` exhaust the even cohomology ring. -/
theorem surjective_aeval_of_one {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    Function.Surjective (aeval (R := K) (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c)) :=
  DirectSum.surjective_aeval_of_one (span_of_one_pow_apply_eq_top hc)

/-- The relations among the powers of a generator `c` of `H²(CPⁿ; K)` are the multiples of
`cⁿ⁺¹ = 0`: the kernel of evaluation at `c` is generated by `X ^ (n + 1)`. -/
theorem ker_aeval_of_one {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    RingHom.ker (aeval (R := K) (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c)) =
      Ideal.span {X ^ (n + 1)} := by
  have hzero : DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ (n + 1) = 0 := by
    rw [DirectSum.of_one_pow_eq_of_apply, eq_zero_of_lt (Nat.lt_succ_self n)
      ((DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ (n + 1)) (n + 1)), map_zero]
  have hmon : (X ^ (n + 1) : K[X]).Monic := monic_X_pow _
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hp
    nontriviality K
    rw [← modByMonic_eq_zero_iff_dvd hmon]
    have hdeg : (p %ₘ X ^ (n + 1)).natDegree < n + 1 := by
      simpa using natDegree_modByMonic_lt p hmon fun h ↦ by
        simpa using congrArg natDegree h
    have hr : aeval (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) (p %ₘ X ^ (n + 1)) = 0 := by
      rw [modByMonic_eq_sub_mul_div p (X ^ (n + 1)), map_sub, map_mul, hp, aeval_X_pow, hzero,
        zero_mul, sub_zero]
    ext d
    rw [coeff_zero]
    by_cases hd : d ≤ n
    · exact DirectSum.coeff_eq_zero_of_aeval_of_one_eq_zero_of_injective hr
        (injective_smul_of_one_pow_apply hc hd)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨q, rfl⟩
    rw [map_mul, aeval_X_pow, hzero, zero_mul]

/-- **The cohomology ring of complex projective space is a truncated polynomial ring**: for a
class `c` spanning `H²(CPⁿ; K)`, evaluating polynomials at `c` is an isomorphism of `K`-algebras
`K[X] / (X ^ (n + 1)) ≃ ⨁ i, H²ⁱ(CPⁿ; K)`. -/
def evenSingularCohomologyAlgEquiv {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    (K[X] ⧸ Ideal.span {(X : K[X]) ^ (n + 1)}) ≃ₐ[K] ⨁ i, (H K n i : Type) :=
  (Ideal.quotientEquivAlgOfEq K (ker_aeval_of_one hc).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_aeval_of_one hc))

/-- The isomorphism `K[X] / (X ^ (n + 1)) ≃ H*(CPⁿ; K)` evaluates a polynomial at `c`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_mk {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    (p : K[X]) :
    evenSingularCohomologyAlgEquiv hc (Ideal.Quotient.mk _ p) =
      aeval (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) p := by
  rw [evenSingularCohomologyAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

end TauCeti.ComplexProjectiveSpace
