/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Basic lemmas on partial linear maps

General lemmas on `LinearPMap` that Mathlib does not provide.

## Main results

* `LinearPMap.domRestrict_domain_le`: the actual restriction domain lies in the restricting
  submodule, for a partial semilinear map.

* `LinearPMap.toLinearMap_toPMap_top` and `LinearPMap.graph_toLinearMap`: converting a
  full-domain partial linear map preserves its action and graph over arbitrary rings and modules.

* `LinearPMap.comp_domain` and `LinearPMap.comp_apply`: the source domain and action of
  admitted semilinear composition.

* `LinearPMap.apply_smul_sub`: a partial semilinear map is semilinear on its domain.

* `LinearPMap.congr_fun`: the value-level part of `LinearPMap.ext_iff`, with the two domain
  memberships as explicit arguments.
* `LinearPMap.neg_smul` and `LinearPMap.smul_neg`: a negation moves through a scalar multiple.
* `LinearPMap.ker_smul`: multiplying by a nonzero scalar does not change the kernel.
* `LinearPMap.apply_eq_neg_smul_of_anticommute`: a linear map preserving `A.domain` and
  anticommuting with `A` negates eigenvalues on eigenvectors.
* `LinearPMap.eq_of_le_of_smul_sub_surjective_of_injective`: an extension `B` of `A` equals `A`
  when `lambda • I - A` is surjective and `lambda • I - B` is injective.
* `LinearPMap.vadd_eq_add_toPMap_top`: `T +ᵥ A` is the sum `A + T.toPMap ⊤`.
* `LinearPMap.exists_eq_add_smul_supSpanSingleton`: every vector of the domain of
  `f.supSpanSingleton x y hx` is `s + c • x` with `s` in the domain of `f`, sent to `f s + σ c • y`.
* `LinearPMap.supSpanSingleton_injective`: extending an injective partial map by `x ↦ y` with `y`
  outside its range keeps it injective.
* `LinearPMap.mem_ker_iff_mem_graph`: the kernel consists of the vectors `x` with `(x, 0)` in the
  graph.
* `Submodule.toLinearPMap_apply_eq_zero_of_not_forall`: a submodule that fails the graph
  criterion yields the zero map on its first projection.
* `LinearPMap.inverse_apply_eq_zero_of_ker_ne_bot`: for a noninjective map, the graph inverse
  is zero on its domain.
* `LinearPMap.exists_apply_eq_iff_mem_graph`: `x` lies in the domain with value `y` exactly when
  `(x, y)` lies in the graph.
* `LinearPMap.exists_apply_eq_of_sub_mem_ker`: a vector differing from a vector of the domain by an
  element of the kernel lies in the domain, with the same value.
* `LinearPMap.mem_graph_add_iff`: the graph of a sum `f + g`, defined on the intersection of the
  domains.
* `LinearPMap.apply_mem_domain_of_anticommute`, `LinearPMap.apply_apply_eq_neg_apply_apply` and
  `LinearPMap.apply_mem_ker_of_anticommute`: an operator anticommuting with `Γ` has `Γ`-invariant
  domain and kernel, and `D (Γ x) = -Γ (D x)`.
* `LinearPMap.map_mem_ker_of_intertwines`: a zero-preserving map `J`, possibly between modules
  over different rings, with `A (J v) = J (T v)` on the domain of `T` sends `ker T` into `ker A`.
* `LinearPMap.range_eq_range_toFun_of_comp`: if `B` maps onto the domain of `f`, then `f ∘ B` has
  the range of `f`.
-/

public section

/-- If a submodule contains a nonzero vector with zero first coordinate, it cannot be the
graph of a partial map. In this case `Submodule.toLinearPMap` acts as zero on its domain. -/
theorem Submodule.toLinearPMap_apply_eq_zero_of_not_forall {R E F : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] {g : Submodule R (E × F)}
    (hg : ¬ ∀ z ∈ g, z.1 = 0 → z.2 = 0) (x : g.toLinearPMap.domain) :
    g.toLinearPMap x = 0 := by
  -- Unfold just the underlying linear map to select the fallback in the graph constructor.
  rw [← LinearPMap.toFun_eq_coe]
  simp only [Submodule.toLinearPMap, dite_eq_right hg]
  exact LinearMap.zero_apply _

namespace LinearPMap

section DomainRestriction

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]

/-- The domain of a domain restriction lies in the restricting submodule. -/
theorem domRestrict_domain_le (f : E →ₛₗ.[σ] F) (D : Submodule R E) :
    (f.domRestrict D).domain ≤ D := by
  rw [domRestrict_domain]
  exact inf_le_left

end DomainRestriction


variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module S F]

/-- Equal partial linear maps take equal values: the value-level part of `LinearPMap.ext_iff`,
with the two domain memberships as explicit arguments. -/
protected theorem congr_fun {f g : E →ₛₗ.[σ] F} (h : f = g) {x : E} (hf : x ∈ f.domain)
    (hg : x ∈ g.domain) : f ⟨x, hf⟩ = g ⟨x, hg⟩ :=
  (LinearPMap.ext_iff.mp h).2 (x := x) (hf := hf) (hg := hg)

/-- A partial semilinear map is semilinear on its domain: `T (c • x - y) = σ c • T x - T y`
whenever `x`, `y` and `c • x - y` lie in the domain. -/
theorem apply_smul_sub (T : E →ₛₗ.[σ] F) (c : R) {x y : E} (hx : x ∈ T.domain)
    (hy : y ∈ T.domain) (hxy : c • x - y ∈ T.domain) :
    T ⟨c • x - y, hxy⟩ = σ c • T ⟨x, hx⟩ - T ⟨y, hy⟩ := by
  have hsub : (⟨c • x - y, hxy⟩ : T.domain) = c • ⟨x, hx⟩ - ⟨y, hy⟩ := Subtype.ext (by simp)
  rw [hsub, map_sub, map_smulₛₗ]

section Composition

variable {T G : Type*} [Ring T] [AddCommGroup G] [Module T G]
  {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]

/-- Composition with a map admitting every intermediate value preserves the source domain. -/
@[simp] theorem comp_domain (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F)
    (H : ∀ x : f.domain, f x ∈ g.domain) :
    (g.comp f H : E →ₛₗ.[ρ] G).domain = f.domain :=
  (rfl)

/-- Composition applies the first map to the admitted value of the second map. -/
@[simp] theorem comp_apply (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F)
    (H : ∀ x : f.domain, f x ∈ g.domain)
    (x : (g.comp f H : E →ₛₗ.[ρ] G).domain) :
    (g.comp f H : E →ₛₗ.[ρ] G) x = g ⟨f x, H x⟩ :=
  (rfl)

end Composition

/-- Negating the scalar negates the scalar multiple of a partial linear map (`LinearPMap` is not a
module, so this is not an instance of `neg_smul`). -/
@[simp]
theorem neg_smul {M : Type*} [Ring M] [Module M F] [SMulCommClass S M F] (c : M)
    (A : E →ₛₗ.[σ] F) : (-c) • A = -(c • A) :=
  LinearPMap.ext rfl fun _ _ _ => _root_.neg_smul _ _

/-- Negating the map negates the scalar multiple of a partial linear map. -/
@[simp]
theorem smul_neg {M : Type*} [Monoid M] [DistribMulAction M F] [SMulCommClass S M F] (c : M)
    (A : E →ₛₗ.[σ] F) : c • (-A) = -(c • A) :=
  LinearPMap.ext rfl fun _ _ _ => _root_.smul_neg _ _

/-- Multiplying a partial linear map by a nonzero scalar does not change its kernel. -/
@[simp]
theorem ker_smul {M : Type*} [Semiring M] [IsCancelMulZero M] [Module M F]
    [Module.IsTorsionFree M F] [SMulCommClass S M F] (f : E →ₛₗ.[σ] F) (c : M) (hc : c ≠ 0) :
    (c • f).ker = f.ker := by
  ext x
  simp only [mem_ker_iff]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ smul_eq_zero_iff_right hc

/-- If a linear map `γ` preserves the domain of `A` and anticommutes with `A` on `D(A)`, then `γ`
sends an eigenvector of `A` with eigenvalue `r` to one with eigenvalue `-r`. -/
theorem apply_eq_neg_smul_of_anticommute {𝕜 E G : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FunLike G E E] [LinearMapClass G 𝕜 E E] {A : E →ₗ.[𝕜] E} {γ : G}
    (hγdom : ∀ x ∈ A.domain, γ x ∈ A.domain)
    (hγA : ∀ x : A.domain, γ (A x) = -A ⟨γ x, hγdom x x.property⟩)
    (x : A.domain) {r : 𝕜} (hx : A x = r • (x : E)) :
    A ⟨γ x, hγdom x x.property⟩ = (-r) • γ x := by
  rw [← neg_neg (A ⟨γ x, hγdom x x.property⟩), ← hγA x, hx, _root_.map_smul, _root_.neg_smul]

/-- **An operator has no proper extension on which a shift stays injective.** If `A ≤ B`,
`lambda • I - A` maps `D(A)` onto `E` and `lambda • I - B` is injective on `D(B)`, then `A = B`.

Unlike `LinearPMap.eq_of_le_of_mem_continuousResolventSet`, no continuity or bounded inverse is
required, so it applies when injectivity of `lambda • I - B` is all that is known about the
extension. -/
theorem eq_of_le_of_smul_sub_surjective_of_injective {A B : E →ₗ.[R] E} {lambda : R}
    (hAB : A ≤ B) (hA : Function.Surjective fun x : A.domain => lambda • (x : E) - A x)
    (hB : Function.Injective fun x : B.domain => lambda • (x : E) - B x) : A = B := by
  -- A vector `y ∈ D(B)` has `lambda • y - B y = lambda • x - A x` for some `x ∈ D(A)`;
  -- injectivity for `B` then forces `y = x`, so `D(B) ⊆ D(A)`.
  refine eq_of_le_of_domain_eq hAB (le_antisymm hAB.1 fun y hy => ?_)
  obtain ⟨x, hx⟩ := hA (lambda • y - B ⟨y, hy⟩)
  obtain ⟨x', hx'coe, hx'val⟩ := exists_of_le hAB x
  have hxy : x' = (⟨y, hy⟩ : B.domain) := by
    refine hB ?_
    simp only [← hx'coe, ← hx'val]
    exact hx
  have hcoe : (x : E) = y := by rw [hx'coe, hxy]
  rw [← hcoe]
  exact x.property

/-- Adding an everywhere defined linear map `T` to a partial linear map `A` by `T +ᵥ A` is the sum
`A + T` with `T` read as a partial map on `⊤`. -/
theorem vadd_eq_add_toPMap_top (T : E →ₛₗ[σ] F) (A : E →ₛₗ.[σ] F) :
    T +ᵥ A = A + T.toPMap ⊤ :=
  ext (inf_top_eq _).symm fun _ _ _ ↦ by simp [add_apply, add_comm]

section supSpanSingleton

variable {K L : Type*} [DivisionRing K] [DivisionRing L] {σ : K →+* L} [Module K E] [Module L F]

/-- Every vector of the domain of `f.supSpanSingleton x y hx` is `s + c • x` with `s` in the domain
of `f`, and the extension sends it to `f s + σ c • y`. -/
theorem exists_eq_add_smul_supSpanSingleton (f : E →ₛₗ.[σ] F) {x : E} (y : F)
    (hx : x ∉ f.domain) (z : (f.supSpanSingleton x y hx).domain) :
    ∃ (s : f.domain) (c : K),
      (z : E) = s + c • x ∧ f.supSpanSingleton x y hx z = f s + σ c • y := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  exact ⟨⟨s, hs⟩, c, rfl, supSpanSingleton_apply_mk f x y hx s hs c⟩

/-- Extending an injective partial map by `x ↦ y` with `y` outside its range keeps it injective. -/
theorem supSpanSingleton_injective {f : E →ₛₗ.[σ] F} (hf : Function.Injective f) {x : E} {y : F}
    (hx : x ∉ f.domain) (hy : y ∉ Set.range f) :
    Function.Injective (f.supSpanSingleton x y hx) := by
  rw [← coe_toFun_eq_coe]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨s, c, hz', hfz⟩ := exists_eq_add_smul_supSpanSingleton f y hx z
  rw [toFun_eq_coe, hfz] at hz
  obtain rfl : c = 0 := by
    by_contra hc
    refine hy ⟨-c⁻¹ • s, ?_⟩
    rw [map_smulₛₗ, eq_neg_of_add_eq_zero_left hz]
    simp [smul_smul, ← _root_.map_mul, hc]
  rw [_root_.map_zero, zero_smul, add_zero, ← f.map_zero] at hz
  ext
  simp [hz', hf hz]

end supSpanSingleton

/-- A vector lies in the kernel of a partial linear map exactly when `(x, 0)` lies in its graph. -/
theorem mem_ker_iff_mem_graph {M : Type*} [AddCommGroup M] [Module R M] (f : E →ₗ.[R] M) {x : E} :
    x ∈ f.ker ↔ (x, 0) ∈ f.graph := by
  simp [mem_ker_iff, eq_comm]

/-- When `f` has nontrivial kernel, swapping its graph does not give a function.
In this case `LinearPMap.inverse` is zero on its domain, the range of `f`. -/
theorem inverse_apply_eq_zero_of_ker_ne_bot {M : Type*} [AddCommGroup M] [Module R M]
    {f : E →ₗ.[R] M} (hf : f.ker ≠ ⊥) (y : f.inverse.domain) : f.inverse y = 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have hbad : ¬ ∀ z ∈ f.graph.map (LinearEquiv.prodComm R E M : E × M →ₗ[R] M × E),
      z.1 = 0 → z.2 = 0 := by
    intro h
    exact hx0 (h (0, x) ⟨(x, 0), (f.mem_ker_iff_mem_graph).mp hx, rfl⟩ rfl)
  -- The inverse applies the graph constructor to the swapped graph, which fails its criterion.
  unfold inverse at y ⊢
  exact Submodule.toLinearPMap_apply_eq_zero_of_not_forall hbad y

/-- A vector `x` lies in the domain of a partial linear map with value `y` exactly when `(x, y)`
lies in its graph. -/
theorem exists_apply_eq_iff_mem_graph {M : Type*} [AddCommGroup M] [Module R M] (f : E →ₗ.[R] M)
    {x : E} {y : M} : (∃ hx : x ∈ f.domain, f ⟨x, hx⟩ = y) ↔ (x, y) ∈ f.graph := by
  simp only [mem_graph_iff, Subtype.exists, exists_and_left, exists_eq_left]

/-- A vector `q` differing from a vector `p` of the domain of a partial linear map `f` by an element
of `ker f` lies in the domain, with the same value. -/
theorem exists_apply_eq_of_sub_mem_ker {M : Type*} [AddCommGroup M] [Module R M]
    {f : E →ₗ.[R] M} {p q : E} (hp : p ∈ f.domain) (h : p - q ∈ f.ker) :
    ∃ hq : q ∈ f.domain, f ⟨q, hq⟩ = f ⟨p, hp⟩ := by
  have hq : q ∈ f.domain := by simpa using f.domain.sub_mem hp (f.ker_le_domain h)
  exact ⟨hq, ((sub_mem_ker_iff (x := ⟨p, hp⟩) (y := ⟨q, hq⟩)).1 h).symm⟩

/-- `(x, z)` lies on the graph of a sum `f + g` exactly when `z = a + b` for points `(x, a)` of
the graph of `f` and `(x, b)` of the graph of `g`. -/
theorem mem_graph_add_iff {M : Type*} [AddCommGroup M] [Module R M] (f g : E →ₗ.[R] M) {x : E}
    {z : M} : (x, z) ∈ (f + g).graph ↔
      ∃ a b, (x, a) ∈ f.graph ∧ (x, b) ∈ g.graph ∧ a + b = z := by
  simp only [← exists_apply_eq_iff_mem_graph]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨_, _, ⟨hx.1, rfl⟩, ⟨hx.2, rfl⟩, (add_apply f g ⟨x, hx⟩).symm⟩
  · rintro ⟨_, _, ⟨hf, rfl⟩, ⟨hg, rfl⟩, rfl⟩
    exact ⟨⟨hf, hg⟩, add_apply f g ⟨x, _⟩⟩

/-- An operator `D` anticommuting with `Γ`, in the sense that `(Γ x, -Γ y)` lies on the graph of
`D` whenever `(x, y)` does, has `Γ`-invariant domain. -/
theorem apply_mem_domain_of_anticommute {G : Type*} [FunLike G E E] {D : E →ₗ.[R] E} {Γ : G}
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) {x : E} (hx : x ∈ D.domain) :
    Γ x ∈ D.domain :=
  mem_domain_of_mem_graph (hΓ x (D ⟨x, hx⟩) (D.mem_graph ⟨x, hx⟩))

/-- An operator `D` anticommuting with `Γ`, in the sense that `(Γ x, -Γ y)` lies on the graph of
`D` whenever `(x, y)` does, satisfies `D (Γ x) = -Γ (D x)` on its domain. -/
theorem apply_apply_eq_neg_apply_apply {G : Type*} [FunLike G E E]
    {D : E →ₗ.[R] E} {Γ : G} (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph)
    (x : D.domain) : D ⟨Γ x, apply_mem_domain_of_anticommute hΓ x.property⟩ = -Γ (D x) :=
  ((image_iff _).2 (hΓ x (D x) (D.mem_graph x))).symm

/-- An operator `D` anticommuting with `Γ`, in the sense that `(Γ x, -Γ y)` lies on the graph of
`D` whenever `(x, y)` does, has `Γ`-invariant kernel. -/
theorem apply_mem_ker_of_anticommute {G : Type*} [FunLike G E E] [LinearMapClass G R E E]
    {D : E →ₗ.[R] E} {Γ : G} (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) {x : E}
    (hx : x ∈ D.ker) : Γ x ∈ D.ker := by
  rw [mem_ker_iff_mem_graph] at hx ⊢
  simpa using hΓ x 0 hx

/-- A zero-preserving map `J`, possibly between modules over different rings, sending the domain of
`T` into that of `A` with `A (J v) = J (T v)` sends the kernel of `T` into the kernel of `A`. -/
theorem map_mem_ker_of_intertwines {G : Type*} [FunLike G E F] [ZeroHomClass G E F]
    {T : E →ₗ.[R] E} {A : F →ₗ.[S] F} {J : G}
    (hJ : ∀ v : T.domain, ∃ h : J v ∈ A.domain, A ⟨J v, h⟩ = J (T v)) {u : E} (hu : u ∈ T.ker) :
    J u ∈ A.ker := by
  obtain ⟨v, rfl, hv⟩ := mem_ker_iff.1 hu
  obtain ⟨h, hAv⟩ := hJ v
  exact mem_ker_iff.2 ⟨⟨J v, h⟩, rfl, by rw [hAv, hv, _root_.map_zero]⟩

/-- If a linear map `B` maps onto the domain of a partial linear map `f`, then `T = f ∘ B` has the
range of `f`. -/
theorem range_eq_range_toFun_of_comp {R X E F : Type*} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] {f : E →ₗ.[R] F}
    {B : X →ₗ[R] E} {T : X →ₗ[R] F} (hrange : LinearMap.range B = f.domain)
    (hT : ∀ x, ∃ hx : B x ∈ f.domain, T x = f ⟨B x, hx⟩) :
    LinearMap.range T = LinearMap.range f.toFun := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨hx, hTx⟩ := hT x
    exact ⟨⟨B x, hx⟩, hTx.symm⟩
  · rintro ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨x, rfl⟩ : u ∈ LinearMap.range B := hrange ▸ hu
    exact ⟨x, (hT x).choose_spec⟩

section FullDomain

variable {K X Y : Type*} [Ring K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- Converting a full-domain partial semilinear map to a semilinear map and back retains its
domain and action. Mathlib's `LinearPMap.toLinearMap` and `LinearMap.toPMap` are semilinear,
so this round trip is stated at that level. -/
@[simp]
theorem toLinearMap_toPMap_top {R S X' Y' : Type*} [Ring R] [Ring S] {σ : R →+* S}
    [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module S Y']
    (T : X' →ₛₗ.[σ] Y') (h : T.domain = ⊤) :
    (T.toLinearMap h).toPMap ⊤ = T := by
  symm
  apply LinearPMap.ext h
  intro x hx hL
  simpa only [LinearMap.toPMap_apply] using
    (T.toLinearMap_apply_eq h (x := x)).symm

/-- A full-domain partial linear map and its associated linear map have the same graph. -/
@[simp]
theorem graph_toLinearMap (T : X →ₗ.[K] Y) (h : T.domain = ⊤) :
    (T.toLinearMap h).graph = T.graph := by
  ext z
  rw [LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · intro hz
    refine ⟨⟨z.1, ?_⟩, rfl, ?_⟩
    · rw [h]
      exact Submodule.mem_top
    · exact (T.toLinearMap_apply_eq h (x := z.1)).symm.trans hz.symm
  · rintro ⟨x, hx, hTx⟩
    calc
      z.2 = T x := hTx.symm
      _ = T.toLinearMap h x := (T.toLinearMap_apply_eq h (x := x)).symm
      _ = T.toLinearMap h z.1 := congrArg (T.toLinearMap h) hx

end FullDomain

end LinearPMap

end
