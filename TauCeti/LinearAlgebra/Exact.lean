/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Dimension.RankNullity

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Exact sequences of linear maps

An injective exact pair identifies the source with the kernel of the second map via
`Function.Exact.linearEquivOfInjective`, with simp formulas for both directions. A scalar killing
the target of an exact pair kills the cokernel of its first map (`Function.Exact.smul_mem_range`).

This file records elementary constructions and consequences for exact pairs of linear maps,
including the exactness of `U' → V → B × A` built from two exact stages `U' → U → B` and
`U → V → A` (`Function.Exact.comp_prod`, with `LinearMap.surjective_prod_of_comp_eq_zero`), the
exactness of products with an identity factor (`Function.Exact.prodMap_id_comp_fst`,
`Function.Exact.id_prodMap_comp_snd`), the left exactness of `Hom` over a noncommutative semiring
(`Function.Exact.lcomp_of_surjective`), its covariant counterpart
(`Function.Exact.compRight_of_injective`), the exactness of transposition over a field
(`Function.Exact.dualMap`), the extension of linear maps along the inclusion of a short exact
sequence with projective quotient (`LinearMap.lcomp_surjective_of_exact_of_projective`), so that a
sequence of finitely generated projective modules is short exact if and only if its transpose is
(`LinearMap.shortExact_dualMap_iff`), the generators and relations of an extension
(`Function.Exact.surjective_coprod`, `Function.Exact.span_range_sumElim_eq_top`,
`TauCeti.ker_coprod_eq_map_prod_top`), the horseshoe step
`TauCeti.exists_surjective_ker_exact`, the exact sequence
`G ⊓ P → G → G ⧸ (G ⊓ P)` for submodules `G` and `P`
(`Submodule.exists_exact_codRestrict_mkQ`), the short exact sequence `0 → ker f → M → range f → 0`
of a linear map (`LinearMap.exact_subtype_rangeRestrict`), which splits when `range f` is
projective (`LinearMap.exists_leftInverse_subtype_ker_of_projective_range`,
`LinearMap.projective_iff_projective_ker_of_projective_range`), the isomorphisms on
kernels and cokernels induced by a map of two-term complexes whose cone `K₀ → C₀ × K₁ → C₁` is
short exact (`Function.Exact.bijective_restrict_ker_of_prod_coprod`,
`Function.Exact.bijective_mapQ_range_of_prod_coprod`, with the cokernel equivalence
`Function.Exact.quotientRangeLinearEquiv`), the exact sequence
`0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0` of a composition, with
middle maps `LinearMap.kerCompToKer`, `LinearMap.kerToCoker` and `LinearMap.cokerToCokerComp`
(`LinearMap.exact_kerCompToKer_kerToCoker` and its neighbours), with
`LinearMap.surjective_kerCompToKer` when `f` is onto, the rank counts along it
(`LinearMap.finrank_ker_comp_eq_finrank_ker_add` and its neighbours) and the compatibilities between
the sequences of the composites of three maps (`LinearMap.kerToCoker_comp_kerCompToKer` and its
neighbours), the exact sequence
`0 → ker (f, g) → ker g → N → 0` of a map `(f, g) : M → N × P` onto its target
(`LinearMap.exact_inclusion_ker_prod`, `LinearMap.surjective_comp_subtype_ker`), with the
resulting rank counts `LinearMap.finrank_ker_comp_of_surjective` and
`LinearMap.finrank_ker_eq_of_surjective_prod`, the rank
`rank X + rank Y - rank T` of the transverse fibre product `{(ξ, η) | α ξ = β η}` of `α : X → T` and
`β : Y → T` (`LinearMap.finrank_ker_coprod_neg_add`, and `LinearMap.finrank_ker_coprod_neg` in
terms of given ranks), the homology rank of a complex over a ring with
`StrongRankCondition` and `HasRankNullity` in terms of the two cokernels
(`LinearMap.finrank_map_mkQ_ker_add_finrank`), and the vanishing of the alternating sum of
ranks along a long exact sequence of finitely generated modules of the shape produced by a homology
theory,

```text
⋯ ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ Aₙ₋₁ ⟶ ⋯ ⟶ A₀ ⟶ B₀ ⟶ C₀ ⟶ 0,
```

(`TauCeti.finsum_neg_one_pow_finrank_eq_zero_of_exact`).  Mathlib's
`Module.sum_neg_one_pow_finrank_eq_zero_of_exact` treats a finite exact sequence indexed by
`Fin (n + 2)` with a single family of spaces; the long exact sequences of homology theories are
instead indexed by `ℕ` with three families of spaces, which is the form taken here. The ring
needs `StrongRankCondition` and the rank–nullity property (`HasRankNullity`), so this holds over a
division ring and over a commutative domain such as `ℤ`, where the rank of a finitely generated
abelian group is the rank of its free part. Its degreewise step is
`Function.Exact.finrank_eq_finrank_range_add_finrank_range`: in an exact pair `A → B → C` with
`range f` and `C` finitely generated, the rank of `B` is the sum of the ranks of the two images.

For four consecutive maps, `LinearMap.finrank_sub_finrank_sub_finrank_of_exact` gives the
alternating rank difference with endpoint kernel corrections.

A short exact sequence `0 → K → X → Y → 0` with `Y` projective splits as `X ≃ K × Y`
(`Function.Exact.exists_linearEquiv_prod_of_projective`). So an extension of projective modules is
projective (`Module.Projective.of_exact`).

For an exact augmented sequence with one family of modules over such a ring,
`TauCeti.sum_range_neg_one_pow_finrank_eq_add_of_exact` records the finite alternating sum
with its final image correction. It applies even when the full resolution is unbounded.
-/

public section

namespace Function.Exact

/-- The product of exact pairs of linear maps is exact. -/
theorem prodMap {R M₁ N₁ P₁ M₂ N₂ P₂ : Type*} [Semiring R]
    [AddCommMonoid M₁] [AddCommMonoid N₁] [AddCommMonoid P₁]
    [AddCommMonoid M₂] [AddCommMonoid N₂] [AddCommMonoid P₂]
    [Module R M₁] [Module R N₁] [Module R P₁] [Module R M₂] [Module R N₂] [Module R P₂]
    {f₁ : M₁ →ₗ[R] N₁} {g₁ : N₁ →ₗ[R] P₁} {f₂ : M₂ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] P₂}
    (h₁ : Exact f₁ g₁) (h₂ : Exact f₂ g₂) :
    Exact (f₁.prodMap f₂) (g₁.prodMap g₂) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y₁, hy₁⟩ := (h₁ x.1).1 (congrArg Prod.fst hx)
    obtain ⟨y₂, hy₂⟩ := (h₂ x.2).1 (congrArg Prod.snd hx)
    exact ⟨(y₁, y₂), by ext <;> assumption⟩
  · rintro ⟨y, rfl⟩
    exact Prod.ext ((h₁ _).2 ⟨y.1, rfl⟩) ((h₂ _).2 ⟨y.2, rfl⟩)

/-- **Composing two exact stages.** If `U' → U → B` and `U → V → A` are exact, and `h : V → B`
extends `g' : U → B` along `f`, then `U' → V → B × A`, with the map `v ↦ (h v, g v)`, is exact. -/
theorem comp_prod {R U' U V B A : Type*} [Semiring R] [AddCommMonoid U']
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid B] [AddCommMonoid A] [Module R U']
    [Module R U] [Module R V] [Module R B] [Module R A] {f' : U' →ₗ[R] U} {g' : U →ₗ[R] B}
    {f : U →ₗ[R] V} {g : V →ₗ[R] A} {h : V →ₗ[R] B} (hfg' : Exact f' g')
    (hfg : Exact f g) (hhf : h ∘ₗ f = g') :
    Exact (f ∘ₗ f') (h.prod g) := by
  have key := addMonoidHom_comp_prod (δ := f'.toAddMonoidHom) (i' := f.toAddMonoidHom)
    (j' := g'.toAddMonoidHom) (p₁' := h.toAddMonoidHom) (p₂' := g.toAddMonoidHom) hfg' hfg
    (AddMonoidHom.ext fun u ↦ LinearMap.congr_fun hhf u)
  simpa only [AddMonoidHom.coe_comp, AddMonoidHom.coe_prod, LinearMap.toAddMonoidHom_coe,
    LinearMap.coe_comp, LinearMap.coe_prod] using key

section ProdMapId

variable {R U V W Z : Type*} [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
  [AddCommMonoid Z] [Module R U] [Module R V] [Module R W] [Module R Z]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W}

/-- If `U → V → W` is exact, then so is `U × Z → V × Z → W`, with maps `f × id` and `g ∘ fst`. -/
theorem prodMap_id_comp_fst (hfg : Exact f g) :
    Exact (f.prodMap (LinearMap.id : Z →ₗ[R] Z)) (g ∘ₗ LinearMap.fst R V Z) := by
  rintro ⟨v, w⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, Set.mem_range,
    LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk.injEq, Prod.exists]
  rw [hfg v]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, w, hu, rfl⟩, fun ⟨u, _, hu, _⟩ ↦ ⟨u, hu⟩⟩

/-- If `U → V → W` is exact, then so is `Z × U → Z × V → W`, with maps `id × f` and `g ∘ snd`. -/
theorem id_prodMap_comp_snd (hfg : Exact f g) :
    Exact ((LinearMap.id : Z →ₗ[R] Z).prodMap f) (g ∘ₗ LinearMap.snd R Z V) := by
  rintro ⟨w, v⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, Set.mem_range,
    LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk.injEq, Prod.exists]
  rw [hfg v]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨w, u, rfl, hu⟩, fun ⟨_, u, _, hu⟩ ↦ ⟨u, hu⟩⟩

end ProdMapId

section Semiring

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- If `M --f--> N --g--> P` is exact at `N`, then so is `M --f--> N --g--> range g`, with `g`
corestricted to its range. When `f` is injective, `0 → M → N → range g → 0` is then a short exact
sequence. -/
theorem rangeRestrict (h : Exact f g) : Exact f g.rangeRestrict := fun x ↦ by
  rw [← h x, ← Subtype.coe_inj]
  simp

/-- If `M --f--> N --g--> P` is exact at `N`, then so is `range f --> N --g--> P`, with the
inclusion of the range of `f`. -/
theorem range_subtype (h : Exact f g) : Exact (LinearMap.range f).subtype g :=
  LinearMap.exact_iff.2 (by rw [Submodule.range_subtype, h.linearMap_ker_eq])

/-- In a commutative ladder with exact top row, the bottom maps restricted to the
vertical images are exact if the last vertical map has trivial kernel. -/
theorem restrict_of_ladder (h : Exact f g) {U V W : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {i : M →ₗ[R] U} {j : N →ₗ[R] V} {k : P →ₗ[R] W} {a : U →ₗ[R] V} {b : V →ₗ[R] W}
    {L : Submodule R U} {S : Submodule R V} {T : Submodule R W}
    (ha : ∀ x ∈ L, a x ∈ S) (hb : ∀ y ∈ S, b y ∈ T)
    (h₁ : a ∘ₗ i = j ∘ₗ f) (h₂ : b ∘ₗ j = k ∘ₗ g)
    (hi : LinearMap.range i = L) (hj : LinearMap.range j = S) (hk : LinearMap.ker k = ⊥) :
    Exact (a.restrict ha) (b.restrict hb) := by
  rw [LinearMap.exact_iff, LinearMap.ker_restrict, LinearMap.range_restrict]
  apply Submodule.map_injective_of_injective S.injective_subtype
  rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
    inf_eq_right.mpr (Submodule.map_le_iff_le_comap.mpr ha)]
  -- Pull the kernel back along j and compute the image along i.
  rw [← hi, ← hj, ← Submodule.map_comap_eq, ← LinearMap.ker_comp, ← LinearMap.range_comp]
  rw [h₁, h₂, LinearMap.ker_comp_of_ker_eq_bot _ hk, h.linearMap_ker_eq, LinearMap.range_comp]

/-- If `M --f--> N --g--> P` is exact at `N` and the scalar `r` kills `P`, then `r` multiplies
`N` into the range of `f`: it kills the cokernel of `f`. -/
theorem smul_mem_range (h : Exact f g) {r : R} (hr : ∀ p : P, r • p = 0) (y : N) :
    r • y ∈ LinearMap.range f :=
  (h _).1 (by rw [map_smul, hr])

/-- An injective first map in an exact pair identifies its source with the kernel of the
second map. -/
noncomputable def linearEquivOfInjective (h : Exact f g) (hf : Function.Injective f) :
    M ≃ₗ[R] g.ker :=
  (LinearEquiv.ofInjective _ hf).trans (LinearEquiv.ofEq _ _ h.linearMap_ker_eq.symm)

/-- The kernel equivalence followed by inclusion is the first map of the exact pair. -/
@[simp]
theorem coe_linearEquivOfInjective_apply (h : Exact f g) (hf : Function.Injective f) (x : M) :
    (h.linearEquivOfInjective hf x : N) = f x :=
  (rfl)

/-- The inverse kernel equivalence lifts an element through the first map. -/
@[simp]
theorem apply_linearEquivOfInjective_symm (h : Exact f g) (hf : Function.Injective f)
    (x : g.ker) : f ((h.linearEquivOfInjective hf).symm x) = x := by
  rw [← coe_linearEquivOfInjective_apply h hf, LinearEquiv.apply_symm_apply]

/-- The inverse kernel equivalence sends the image of an element back to that element. -/
@[simp]
theorem linearEquivOfInjective_symm_mk (h : Exact f g) (hf : Function.Injective f)
    (x : M) (hx : f x ∈ g.ker) : (h.linearEquivOfInjective hf).symm ⟨f x, hx⟩ = x :=
  hf (by simp)

end Semiring

/-- **Left exactness of `Hom`** over a possibly noncommutative semiring. If
`M₁ --f--> M₂ --g--> M₃ → 0` is exact, then precomposition gives a sequence
`(M₃ →ₗ[R] Q) → (M₂ →ₗ[R] Q) → (M₁ →ₗ[R] Q)` that is exact in the middle, for any semiring `T` of
scalars acting on the `Hom` modules through `Q`. Together with
`LinearMap.lcomp_injective_of_surjective`, this says that `0 → Hom(M₃, Q) → Hom(M₂, Q) → Hom(M₁, Q)`
is exact. Only the middle module `M₂` needs negation.

This generalizes Mathlib's `LinearMap.exact_lcomp_of_exact_of_surjective`, removing commutativity
and negation on `R` as well as negation on `M₁`, `M₃`, and `Q`. -/
theorem lcomp_of_surjective {R T M₁ M₂ M₃ : Type*} (Q : Type*) [Semiring R] [Semiring T]
    [AddCommMonoid M₁] [AddCommGroup M₂] [AddCommMonoid M₃] [AddCommMonoid Q]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R Q] [Module T Q] [SMulCommClass R T Q]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (exac : Exact f g) (surj : Function.Surjective g) :
    Exact (LinearMap.lcomp T Q g) (LinearMap.lcomp T Q f) := by
  intro h
  simp only [LinearMap.lcomp_apply', Set.mem_range]
  refine ⟨fun hh ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · -- Pick a set-theoretic section `s` of `g`; `h ∘ s` is independent of the choice and linear.
    let s : M₃ → M₂ := Function.surjInv surj
    have hker : LinearMap.ker g ≤ LinearMap.ker h := by
      rw [exac.linearMap_ker_eq]
      exact LinearMap.range_le_ker_iff.mpr hh
    have hinv (x : M₂) : h (s (g x)) = h x := by
      apply h.sub_mem_ker_iff_eq.mp
      exact hker (g.sub_mem_ker_iff_eq.mpr (Function.surjInv_eq surj (g x)))
    refine ⟨{
      toFun := fun z ↦ h (s z)
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨x₁, rfl⟩ := surj z₁
        obtain ⟨x₂, rfl⟩ := surj z₂
        rw [← map_add g]
        simp only [hinv, map_add h]
      map_smul' := fun r z ↦ by
        obtain ⟨x, rfl⟩ := surj z
        rw [← map_smul g]
        simp only [hinv, map_smul h, RingHom.id_apply] },
      LinearMap.ext hinv⟩
  · rw [← hy, LinearMap.comp_assoc, exac.linearMap_comp_eq_zero, LinearMap.comp_zero y]

/-- If `f` is injective and `Function.Exact f g` holds, postcomposition gives an exact pair
`Hom(P, M₁) → Hom(P, M₂) → Hom(P, M₃)`. The semiring `T` acts through the codomains.
For semimodules, a trivial kernel alone need not make `f` injective. -/
theorem compRight_of_injective {R T M₁ M₂ M₃ : Type*} (P : Type*) [Semiring R]
    [Semiring T] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid P]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R P] [Module T M₁] [Module T M₂]
    [Module T M₃] [SMulCommClass R T M₁] [SMulCommClass R T M₂] [SMulCommClass R T M₃]
    [LinearMap.CompatibleSMul M₁ M₂ T R] [LinearMap.CompatibleSMul M₂ M₃ T R]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (exac : Function.Exact f g)
    (inj : Function.Injective f) :
    Function.Exact (f.compRight T : (P →ₗ[R] M₁) →ₗ[T] (P →ₗ[R] M₂))
      (g.compRight T : (P →ₗ[R] M₂) →ₗ[T] (P →ₗ[R] M₃)) := by
  intro h
  refine ⟨fun hh ↦ ?_, ?_⟩
  · have hmem : ∀ x, h x ∈ LinearMap.range f := fun x ↦
      (exac (h x)).mp (by simpa using LinearMap.congr_fun hh x)
    refine ⟨(LinearEquiv.ofInjective f inj).symm.toLinearMap.comp
      (h.codRestrict (LinearMap.range f) hmem), ?_⟩
    ext x
    simp
  · rintro ⟨u, rfl⟩
    ext x
    simp [exac.apply_apply_eq_zero]

/-- **Transposition is exact over a field.** If `V₁ --f--> V₂ --g--> V₃` is exact, so is
`V₃* --g*--> V₂* --f*--> V₁*`: a functional on `V₂` vanishing on the range of `f`, which is the
kernel of `g`, factors through `g`. -/
theorem dualMap {K V₁ V₂ V₃ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [AddCommGroup V₃] [Module K V₃] {f : V₁ →ₗ[K] V₂} {g : V₂ →ₗ[K] V₃}
    (h : Exact f g) : Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, h.linearMap_ker_eq]

/-- Given an exact sequence `M₁ → M → M₂`, a surjection `π₁ : P₁ → M₁` and a lift `σ : P₂ → M`
of a surjection `π₂ : P₂ → M₂`, the combined generator map `(x, y) ↦ f (π₁ x) + σ y` of `M` is
surjective. -/
theorem surjective_coprod {R : Type*} [Semiring R] {M₁ M M₂ : Type*} [AddCommMonoid M₁]
    [Module R M₁] [AddCommGroup M] [Module R M] [AddCommMonoid M₂] [Module R M₂] {P₁ P₂ : Type*}
    [AddCommMonoid P₁] [Module R P₁] [AddCommMonoid P₂] [Module R P₂] {f : M₁ →ₗ[R] M}
    {g : M →ₗ[R] M₂} (hfg : Exact f g) {π₁ : P₁ →ₗ[R] M₁} (hπ₁ : Function.Surjective π₁)
    {π₂ : P₂ →ₗ[R] M₂} (hπ₂ : Function.Surjective π₂) {σ : P₂ →ₗ[R] M} (hσ : g ∘ₗ σ = π₂) :
    Function.Surjective ((f ∘ₗ π₁).coprod σ) := by
  intro m
  obtain ⟨y, hy⟩ := hπ₂ (g m)
  have hsub : m - σ y ∈ LinearMap.range f := by
    rw [← hfg.linearMap_ker_eq, g.sub_mem_ker_iff_eq]
    rw [← LinearMap.comp_apply g σ, hσ]
    exact hy.symm
  obtain ⟨m₁, hm₁⟩ := LinearMap.mem_range.mp hsub
  obtain ⟨x, rfl⟩ := hπ₁ m₁
  exact ⟨(x, y), by simp [hm₁]⟩

/-- Let `M₁ → M₂ → M₃` be exact with maps `f` and `g`. If `a` spans `M₁` and the `g (v i)` span
`M₃`, then the `v i` and the `f (a k)` together span `M₂`. -/
theorem span_range_sumElim_eq_top {R M₁ M₂ M₃ ι κ : Type*} [Ring R] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup M₃] [Module R M₁] [Module R M₂] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hfg : Exact f g) {v : ι → M₂}
    (hv : Submodule.span R (Set.range (g ∘ v)) = ⊤) {a : κ → M₁}
    (ha : Submodule.span R (Set.range a) = ⊤) :
    Submodule.span R (Set.range (Sum.elim v (f ∘ a))) = ⊤ := by
  have hv' : (Submodule.span R (Set.range v)).map g = ⊤ := by
    rwa [Submodule.map_span, ← Set.range_comp]
  have ha' : Submodule.span R (Set.range (f ∘ a)) = LinearMap.ker g := by
    rw [hfg.linearMap_ker_eq, Set.range_comp, ← Submodule.map_span, ha, Submodule.map_top]
  rw [Set.Sum.elim_range, Submodule.span_union, ha', ← Submodule.comap_map_eq, hv',
    Submodule.comap_top]

/-- If `M --f--> N --g--> P` is exact at `N` and both `range f` and `range g` are finitely
generated (for instance when `M` is finite and `P` is Noetherian), then `N` is finite. -/
theorem moduleFinite {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommMonoid P] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (h : Exact f g) [Module.Finite R (LinearMap.range f)]
    [Module.Finite R (LinearMap.range g)] : Module.Finite R N := by
  apply Module.Finite.of_fg_range_of_fg_ker g (Module.Finite.iff_fg.mp inferInstance)
  rw [h.linearMap_ker_eq]
  exact Module.Finite.iff_fg.mp inferInstance

section TwoTermComplex

open LinearMap

/-- If the sequence `K₀ → C₀ × K₁ → C₁`, given by `(α₀, δ)` and by `d - α₁`, is exact, then the
square formed by `δ`, `d`, `α₀` and `α₁` commutes: `d ∘ α₀ = α₁ ∘ δ`. -/
theorem comp_eq_comp_of_prod_coprod {R : Type*} [Semiring R] {K₀ K₁ C₀ C₁ : Type*}
    [AddCommMonoid K₀] [Module R K₀] [AddCommMonoid K₁] [Module R K₁] [AddCommMonoid C₀]
    [Module R C₀] [AddCommGroup C₁] [Module R C₁] {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁}
    {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁} (h : Exact (α₀.prod δ) (d.coprod (-α₁))) :
    d ∘ₗ α₀ = α₁ ∘ₗ δ := by
  ext x
  simpa [add_neg_eq_zero] using h.apply_apply_eq_zero x

/-- **A two-term complex map with exact cone is an isomorphism on kernels.** If
`0 → K₀ → C₀ × K₁ → C₁`, given by `(α₀, δ)` and by `d - α₁`, is exact, then `α₀` restricts to a
bijection `ker δ → ker d`. -/
theorem bijective_restrict_ker_of_prod_coprod {R : Type*} [Semiring R] {K₀ K₁ C₀ C₁ : Type*}
    [AddCommMonoid K₀] [Module R K₀] [AddCommMonoid K₁] [Module R K₁] [AddCommMonoid C₀]
    [Module R C₀] [AddCommGroup C₁] [Module R C₁] {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁}
    {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁}
    (hinj : Function.Injective (α₀.prod δ)) (h : Exact (α₀.prod δ) (d.coprod (-α₁))) :
    Function.Bijective (α₀.restrict (p := ker δ) (q := ker d) fun x hx ↦ by
      rw [mem_ker, ← LinearMap.comp_apply, h.comp_eq_comp_of_prod_coprod, LinearMap.comp_apply,
        mem_ker.1 hx, map_zero]) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (hinj (Prod.ext (congrArg Subtype.val hxy) ?_)), ?_⟩
  · simp [mem_ker.1 x.property, mem_ker.1 y.property]
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := (h (c, 0)).1 (by simpa using hc)
    exact ⟨⟨x, mem_ker.2 (congrArg Prod.snd hx)⟩, Subtype.ext (congrArg Prod.fst hx)⟩

/-- **A two-term complex map with exact cone is an isomorphism on cokernels.** If
`K₀ → C₀ × K₁ → C₁ → 0`, given by `(α₀, δ)` and by `d - α₁`, is exact, then `α₁` induces a
bijection `K₁ ⧸ range δ → C₁ ⧸ range d`. -/
theorem bijective_mapQ_range_of_prod_coprod {R : Type*} [Ring R] {K₀ K₁ C₀ C₁ : Type*}
    [AddCommMonoid K₀] [Module R K₀] [AddCommGroup K₁] [Module R K₁] [AddCommGroup C₀]
    [Module R C₀] [AddCommGroup C₁] [Module R C₁] {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁}
    {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁}
    (h : Exact (α₀.prod δ) (d.coprod (-α₁))) (hsurj : Function.Surjective (d.coprod (-α₁))) :
    Function.Bijective ((range δ).mapQ (range d) α₁ (by
      rintro _ ⟨x, rfl⟩
      exact ⟨α₀ x,
        by rw [← LinearMap.comp_apply, h.comp_eq_comp_of_prod_coprod, LinearMap.comp_apply]⟩)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun y ↦ ?_⟩
  · induction y using Submodule.Quotient.induction_on with | H k => ?_
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
    obtain ⟨x, hx⟩ := (h (c, k)).1 (by simp [hc])
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, congrArg Prod.snd hx⟩
  · induction y using Submodule.Quotient.induction_on with | H c => ?_
    obtain ⟨⟨c₀, k⟩, hck⟩ := hsurj c
    refine ⟨Submodule.Quotient.mk (-k), (Submodule.Quotient.eq _).2 ⟨-c₀, ?_⟩⟩
    simp only [coprod_apply] at hck
    simp [← hck]

variable {R : Type*} [Ring R] {K₀ K₁ C₀ C₁ : Type*} [AddCommMonoid K₀] [Module R K₀]
  [AddCommGroup K₁] [Module R K₁] [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁]
  [Module R C₁] {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁} {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁}

/-- **The cokernel equivalence of a two-term complex map with exact cone.** If
`K₀ → C₀ × K₁ → C₁ → 0`, given by `(α₀, δ)` and by `d - α₁`, is exact, then `α₁` induces a
linear equivalence `K₁ ⧸ range δ ≃ C₁ ⧸ range d`. -/
noncomputable def quotientRangeLinearEquiv (h : Exact (α₀.prod δ) (d.coprod (-α₁)))
    (hsurj : Function.Surjective (d.coprod (-α₁))) : (K₁ ⧸ range δ) ≃ₗ[R] C₁ ⧸ range d :=
  LinearEquiv.ofBijective _ (h.bijective_mapQ_range_of_prod_coprod hsurj)

/-- The cokernel equivalence of a two-term complex map with exact cone sends the class of `x` to
the class of `α₁ x`. -/
@[simp]
theorem quotientRangeLinearEquiv_mk (h : Exact (α₀.prod δ) (d.coprod (-α₁)))
    (hsurj : Function.Surjective (d.coprod (-α₁))) (x : K₁) :
    h.quotientRangeLinearEquiv hsurj (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (α₁ x) := by
  rw [quotientRangeLinearEquiv, LinearEquiv.ofBijective_apply, Submodule.mapQ_apply]

/-- The inverse cokernel equivalence of a two-term complex map with exact cone sends the class of
`α₁ x` to the class of `x`. -/
@[simp]
theorem quotientRangeLinearEquiv_symm_mk (h : Exact (α₀.prod δ) (d.coprod (-α₁)))
    (hsurj : Function.Surjective (d.coprod (-α₁))) (x : K₁) :
    (h.quotientRangeLinearEquiv hsurj).symm (Submodule.Quotient.mk (α₁ x)) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, quotientRangeLinearEquiv_mk]

end TwoTermComplex

universe v in
/-- In a short exact sequence `0 ⟶ M ⟶ N ⟶ P ⟶ 0` of modules over a ring with
`StrongRankCondition` and `HasRankNullity`, with `N` finitely generated,
`rank N = rank M + rank P`. -/
theorem finrank_eq_add {k M P : Type*} {N : Type v} [Ring k] [StrongRankCondition k]
    [HasRankNullity.{v} k] [AddCommMonoid M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] [Module.Finite k N] {f : M →ₗ[k] N} {g : N →ₗ[k] P}
    (h : Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.finrank k N = Module.finrank k M + Module.finrank k P := by
  rw [← g.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hg, finrank_top,
    h.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf, add_comm]

universe v in
/-- In an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, with `range f` and `C` finitely generated, the rank of `B` is the sum of the
ranks of the two images. Compare `LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact`,
which assumes instead that `B` is finitely generated. -/
theorem finrank_eq_finrank_range_add_finrank_range {k A C : Type*} {B : Type v} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{v} k] [AddCommMonoid A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] {f : A →ₗ[k] B} {g : B →ₗ[k] C}
    [Module.Finite k (LinearMap.range f)] [Module.Finite k C] (h : Exact f g) :
    Module.finrank k B =
      Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) := by
  have : Module.Finite k (LinearMap.ker g) := h.linearMap_ker_eq ▸ inferInstance
  rw [← g.finrank_range_add_finrank_ker_of_finite_ker, h.linearMap_ker_eq, add_comm]

section Projective

variable {R K X Y : Type*} [Semiring R] [AddCommGroup K] [Module R K] [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] [Module.Projective R Y] {f : K →ₗ[R] X}
  {g : X →ₗ[R] Y}

/-- **A short exact sequence onto a projective module splits.** If `0 → K → X → Y → 0` is exact
and `Y` is projective, then `X ≃ K × Y` compatibly with the inclusion of `K` and the projection
onto `Y`. -/
theorem exists_linearEquiv_prod_of_projective (hfg : Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) :
    ∃ e : X ≃ₗ[R] K × Y, f = e.symm.toLinearMap ∘ₗ LinearMap.inl R K Y ∧
      g = LinearMap.snd R K Y ∘ₗ e.toLinearMap := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, he⟩ := (hfg.splitSurjectiveEquiv hf) ⟨s, hs⟩
  exact ⟨e, he⟩

end Projective

end Function.Exact

/-- An extension of projective modules is projective. -/
theorem Module.Projective.of_exact {R N M P : Type*} [Semiring R] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module.Projective R N]
    [Module.Projective R P] {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) : Module.Projective R M :=
  have ⟨e, _⟩ := h.exists_linearEquiv_prod_of_projective hf hg
  .of_equiv e.symm

namespace Submodule

open LinearMap

/-- For submodules `G` and `P` of `M`, the map `G → G ⧸ (G ⊓ P)`, realised as `G → P.mkQ '' G`, is
surjective, and exact after any map `f` whose range in `G` is `G ⊓ P`. -/
theorem exists_exact_codRestrict_mkQ {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {X : Type*} [AddCommMonoid X] [Module R X] (G P : Submodule R M) {f : X →ₗ[R] G}
    (hf : ∀ g : G, g ∈ range f ↔ (g : M) ∈ P) :
    ∃ q : G →ₗ[R] G.map P.mkQ, Function.Surjective q ∧ Function.Exact f q ∧
      (G.map P.mkQ).subtype ∘ₗ q = P.mkQ ∘ₗ G.subtype := by
  refine ⟨(P.mkQ ∘ₗ G.subtype).codRestrict _ fun g ↦ mem_map_of_mem g.property, ?_,
    exact_iff.mpr <| ext fun g ↦ ?_, subtype_comp_codRestrict _ _ _⟩
  · rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, by ext; simp⟩
  · rw [hf, mem_ker, ← Subtype.coe_inj]
    simp [Quotient.mk_eq_zero]

end Submodule

namespace TauCeti

/-- If `M --f--> N --g--> P` is exact at `N` and both `M` and `P` are trivial, then so is `N`. -/
theorem subsingleton_of_exact {M N P : Type*} [Zero P] {f : M → N} {g : N → P}
    (h : Function.Exact f g) [Subsingleton M] [Subsingleton P] : Subsingleton N :=
  ⟨fun x y ↦ by
    -- `P` is trivial, so both `x` and `y` are hit by `f`; `M` is trivial, so by the same element.
    obtain ⟨a, rfl⟩ := (h x).1 (Subsingleton.elim _ _)
    obtain ⟨b, rfl⟩ := (h y).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim a b]⟩

section ShortExact

open LinearMap

variable {R : Type*} [Semiring R] {M₁ M M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
  [AddCommGroup M] [Module R M] [AddCommMonoid M₂] [Module R M₂]
  {P₁ P₂ Q₂ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommMonoid P₂] [Module R P₂]
  [AddCommMonoid Q₂] [Module R Q₂]

/-- **The relations of an extension.** Let `f : M₁ → M` be injective and `g : M → M₂` kill its
image. Let `π₁ : P₁ → M₁` be a map, `π₂ : P₂ → M₂` a map whose kernel is the image of the
relations `φ : Q₂ → P₂`, and `σ : P₂ → M` a lift of `π₂` through `g`. Let `X : Q₂ → P₁` express
the lifted relations through `π₁`: `(f ∘ π₁) ∘ X = σ ∘ φ`. Then the kernel of the combined generator
map `(x, y) ↦ f (π₁ x) + σ y` is the image of `ker π₁ × Q₂` under `(x, z) ↦ (x - X z, φ z)`. In
matrix terms, relation matrices `ψ` of `M₁` and `φ` of `M₂` give the block upper triangular
relation matrix `[[ψ, -X], [0, φ]]` of `M`. -/
theorem ker_coprod_eq_map_prod_top {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂}
    (hf : Function.Injective f) (hgf : g ∘ₗ f = 0) (π₁ : P₁ →ₗ[R] M₁) {π₂ : P₂ →ₗ[R] M₂}
    {φ : Q₂ →ₗ[R] P₂} (hφ : range φ = ker π₂) {σ : P₂ →ₗ[R] M} (hσ : g ∘ₗ σ = π₂)
    {X : Q₂ →ₗ[R] P₁} (hX : (f ∘ₗ π₁) ∘ₗ X = σ ∘ₗ φ) :
    ker ((f ∘ₗ π₁).coprod σ) =
      ((ker π₁).prod ⊤).map ((fst R P₁ Q₂ - X ∘ₗ snd R P₁ Q₂).prod (φ ∘ₗ snd R P₁ Q₂)) := by
  have hX' (z : Q₂) : f (π₁ (X z)) = σ (φ z) := LinearMap.congr_fun hX z
  set T := (fst R P₁ Q₂ - X ∘ₗ snd R P₁ Q₂).prod (φ ∘ₗ snd R P₁ Q₂)
  have hT (x : P₁) (z : Q₂) : T (x, z) = (x - X z, φ z) := rfl
  ext ⟨x, y⟩
  rw [mem_ker, coprod_apply, comp_apply]
  constructor
  · intro h
    -- The second coordinate is a relation of `M₂`, hence of the form `φ z`.
    have hy : y ∈ range φ := by
      rw [hφ, mem_ker, ← hσ, comp_apply]
      simpa [← comp_apply g f, hgf] using congrArg g h
    obtain ⟨z, rfl⟩ := hy
    refine ⟨(x + X z, z), ⟨mem_ker.2 (hf ?_), trivial⟩, by rw [hT, add_sub_cancel_right]⟩
    rw [map_add, map_add, hX', h, map_zero]
  · rintro ⟨⟨x', z⟩, ⟨hx', -⟩, hxy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hT x' z ▸ hxy)
    rw [← comp_apply f π₁, map_sub]
    simp [mem_ker.1 hx', hX']

/-- **The horseshoe step.** Given a short exact sequence `0 → M₁ --f--> M --g--> M₂ → 0`, a
surjection `π₁ : P₁ → M₁` and a surjection `π₂ : P₂ → M₂` from a projective module, there is a
surjection `π : P₁ × P₂ → M` with `π ∘ inl = f ∘ π₁` and `g ∘ π = π₂ ∘ snd`, so that `π₁`, `π`
and `π₂` form a map to the given sequence from the split sequence
`0 → P₁ --inl--> P₁ × P₂ --snd--> P₂ → 0`. Restricting `inl` and `snd` to the kernels makes
`ker π` an extension of `ker π₂` by `ker π₁`. -/
theorem exists_surjective_ker_exact [Module.Projective R P₂] {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {π₁ : P₁ →ₗ[R] M₁} (hπ₁ : Function.Surjective π₁)
    {π₂ : P₂ →ₗ[R] M₂} (hπ₂ : Function.Surjective π₂) :
    ∃ π : (P₁ × P₂) →ₗ[R] M, Function.Surjective π ∧
      π ∘ₗ inl R P₁ P₂ = f ∘ₗ π₁ ∧ g ∘ₗ π = π₂ ∘ₗ snd R P₁ P₂ ∧
      ∃ (i : ker π₁ →ₗ[R] ker π) (p : ker π →ₗ[R] ker π₂),
        (∀ x, (i x : P₁ × P₂) = ((x : P₁), 0)) ∧ (∀ z, (p z : P₂) = (z : P₁ × P₂).2) ∧
        Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  -- Lift `π₂` along `g` to `σ : P₂ → M`, and send `(x, y)` to `f (π₁ x) + σ y`.
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g π₂ hg
  have hgσ (y : P₂) : g (σ y) = π₂ y := LinearMap.congr_fun hσ y
  -- Every element of `ker g` is `f (π₁ x)` for some `x`.
  have hlift {m : M} (hm : g m = 0) : ∃ x, (f ∘ₗ π₁) x = m := by
    obtain ⟨m₁, rfl⟩ := (hfg m).mp hm
    obtain ⟨x, rfl⟩ := hπ₁ m₁
    exact ⟨x, rfl⟩
  let π := (f ∘ₗ π₁).coprod σ
  have hπ (z : P₁ × P₂) : π z = f (π₁ z.1) + σ z.2 := rfl
  refine ⟨π, hfg.surjective_coprod hπ₁ hπ₂ hσ, coprod_inl _ _, LinearMap.ext fun z ↦ ?_,
    (inl R _ _).restrict fun x hx ↦ ?_, (snd R _ _).restrict fun z hz ↦ ?_, fun _ ↦ rfl,
    fun _ ↦ rfl, fun x y hxy ↦ ?_, fun z ↦ ?_, fun y ↦ ?_⟩
  · simp [hπ, hgσ, hfg.apply_apply_eq_zero]
  · simp_all
  · rw [mem_ker] at hz ⊢
    simpa [hπ, hgσ, hfg.apply_apply_eq_zero] using congrArg g hz
  · exact Subtype.ext (Prod.ext_iff.mp (congrArg Subtype.val hxy)).1
  · obtain ⟨⟨x, y⟩, hz⟩ := z
    have hz' : f (π₁ x) + σ y = 0 := (hπ _).symm.trans hz
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hy : y = 0 := congrArg Subtype.val h
      subst hy
      exact ⟨⟨x, mem_ker.mpr (hf (by simpa using hz'))⟩, rfl⟩
    · rintro ⟨x', hx'⟩
      exact Subtype.ext (congrArg (fun z ↦ (Subtype.val z).2) hx').symm
  · obtain ⟨y, hy⟩ := y
    obtain ⟨x, hx⟩ := hlift (m := σ y) (by rwa [hgσ, ← mem_ker])
    refine ⟨⟨(-x, y), ?_⟩, rfl⟩
    rw [mem_ker, coprod_apply, map_neg, hx, neg_add_cancel]

end ShortExact

universe u v in
/-- Let `A → B → C` and `A → B' → C'` be exact with `A → B` and `A → B'` injective, and let
`0 → B → B' → W → 0` be short exact. Over a ring with `StrongRankCondition` and `HasRankNullity`,
if `B` and `W` are finitely generated, then the image of `B' → C'` has the rank of the image of
`B → C` plus that of `W`. -/
theorem finrank_range_eq_finrank_range_add_of_exact {k A C C' W : Type*} {B : Type u} {B' : Type v}
    [Ring k] [StrongRankCondition k] [hRNu : HasRankNullity.{u} k] [HasRankNullity.{v} k]
    [AddCommMonoid A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup B'] [Module k B'] [AddCommGroup C']
    [Module k C'] [AddCommGroup W] [Module k W] [Module.Finite k B]
    [Module.Finite k W] {f : A →ₗ[k] B} {g : B →ₗ[k] C} {f' : A →ₗ[k] B'}
    {g' : B' →ₗ[k] C'} {j : B →ₗ[k] B'} {p : B' →ₗ[k] W}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hf' : Function.Injective f')
    (hfg' : Function.Exact f' g') (hj : Function.Injective j)
    (hjp : Function.Exact j p) (hp : Function.Surjective p) :
    Module.finrank k (LinearMap.range g') =
      Module.finrank k (LinearMap.range g) + Module.finrank k W := by
  have : Module.Finite k B' := Module.Finite.of_exact hjp hp
  have e₁ := by
    -- The two rank–nullity instances differ only in universe, so search sees the latter.
    letI : HasRankNullity.{u} k := hRNu
    exact hfg.rangeRestrict.finrank_eq_add hf g.surjective_rangeRestrict
  have e₂ := hfg'.rangeRestrict.finrank_eq_add hf' g'.surjective_rangeRestrict
  have e₃ := hjp.finrank_eq_add hj hp
  omega

section AugmentedExact

open Module

universe u

variable {k : Type*} [Ring k] [StrongRankCondition k] [HasRankNullity.{u} k] {X : ℕ → Type u}
  {M : Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [AddCommGroup M] [Module k M]

/-- The alternating rank sum of an exact augmented sequence through degree `n` equals
`rank M` plus the signed rank of the image of the next differential. Only the terms through
`n` need be finitely generated and exact; neither the whole sequence nor its augmentation need be
bounded. The ring `k` needs `StrongRankCondition` and `HasRankNullity`, as division rings and
commutative domains such as `ℤ` have. -/
theorem sum_range_neg_one_pow_finrank_eq_add_of_exact
    (d : ∀ i, X (i + 1) →ₗ[k] X i) (π : X 0 →ₗ[k] M)
    (hπ : Function.Surjective π) (h₀ : Function.Exact (d 0) π) (n : ℕ)
    (hd : ∀ i < n, Function.Exact (d (i + 1)) (d i))
    (hfinite : ∀ i ≤ n, Module.Finite k (X i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (X i) =
      finrank k M + (-1 : ℤ) ^ n * finrank k (LinearMap.range (d n)) := by
  induction n with
  | zero =>
    let _ := hfinite 0 le_rfl
    have hdim : finrank k (X 0) = finrank k M + finrank k (LinearMap.range (d 0)) := by
      rw [← π.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hπ, finrank_top,
        h₀.linearMap_ker_eq]
    simpa only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_add] using
      congrArg (Nat.cast : ℕ → ℤ) hdim
  | succ n ih =>
    let _ := hfinite (n + 1) le_rfl
    have hdim : finrank k (X (n + 1)) =
        finrank k (LinearMap.range (d n)) + finrank k (LinearMap.range (d (n + 1))) := by
      rw [← (d n).finrank_range_add_finrank_ker, (hd n (Nat.lt_succ_self n)).linearMap_ker_eq]
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hfinite i (hi.trans n.le_succ)),
      hdim, Nat.cast_add, pow_succ]
    ring

end AugmentedExact

section LongExact

open Module

variable {k : Type*} [Ring k] [StrongRankCondition k] [HasRankNullity.{u} k] {A B C : ℕ → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
  {f : ∀ n, A n →ₗ[k] B n} {g : ∀ n, B n →ₗ[k] C n} {δ : ∀ n, C (n + 1) →ₗ[k] A n}

/-- The terms of a long exact sequence `⋯ ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ Aₙ₋₁ ⟶ ⋯ ⟶ C₀ ⟶ 0` of modules
satisfy the truncated Euler relation: the alternating sum through degree `n` of
`rank Aᵢ - rank Bᵢ + rank Cᵢ` is, up to the sign `(-1)ⁿ`, the rank of the image of the
connecting map `Cₙ₊₁ ⟶ Aₙ` that the truncation cuts off. Only the terms `Aᵢ` and `Cᵢ` and
exactness through degree `n` are needed, and `k` needs `StrongRankCondition` and
`HasRankNullity`. -/
theorem sum_range_neg_one_pow_finrank_eq_of_exact {n : ℕ}
    (hfg : ∀ i ≤ n, Function.Exact (f i) (g i))
    (hgδ : ∀ i < n, Function.Exact (g (i + 1)) (δ i))
    (hδf : ∀ i ≤ n, Function.Exact (δ i) (f i))
    (hg : Function.Surjective (g 0)) (hA : ∀ i ≤ n, Module.Finite k (A i))
    (hC : ∀ i ≤ n, Module.Finite k (C i)) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * (finrank k (A i) - finrank k (B i) + finrank k (C i)) =
      (-1) ^ n * finrank k (LinearMap.range (δ n)) := by
  -- Rank--nullity at each map, with kernels replaced by images through exactness.
  have hA' (i : ℕ) (hi : i ≤ n) : finrank k (A i) =
      finrank k (LinearMap.range (δ i)) + finrank k (LinearMap.range (f i)) := by
    have := hA i hi
    rw [← (f i).finrank_range_add_finrank_ker, (hδf i hi).linearMap_ker_eq, add_comm]
  have hB (i : ℕ) (hi : i ≤ n) : finrank k (B i) =
      finrank k (LinearMap.range (f i)) + finrank k (LinearMap.range (g i)) := by
    have := hA i hi
    have := hC i hi
    exact (hfg i hi).finrank_eq_finrank_range_add_finrank_range
  have hC' (i : ℕ) (hi : i + 1 ≤ n) : finrank k (C (i + 1)) =
      finrank k (LinearMap.range (g (i + 1))) + finrank k (LinearMap.range (δ i)) := by
    have := hC (i + 1) hi
    rw [← (δ i).finrank_range_add_finrank_ker, (hgδ i hi).linearMap_ker_eq, add_comm]
  have hC₀ : finrank k (C 0) = finrank k (LinearMap.range (g 0)) := by
    rw [LinearMap.range_eq_top.2 hg, finrank_top]
  clear hA hC hfg hgδ hδf
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, hA' 0 le_rfl, hB 0 le_rfl, hC₀]
    push_cast
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hA' i (hi.trans n.le_succ))
        (fun i hi ↦ hB i (hi.trans n.le_succ)) (fun i hi ↦ hC' i (hi.trans n.le_succ)),
      hA' (n + 1) le_rfl, hB (n + 1) le_rfl, hC' n le_rfl]
    push_cast
    ring

/-- **The Euler characteristic of a long exact sequence vanishes.**  For a long exact sequence
`⋯ ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ Aₙ₋₁ ⟶ ⋯ ⟶ C₀ ⟶ 0` of finitely generated modules over a ring with the
rank–nullity property, in which only finitely many `Aₙ` have nonzero rank, the alternating sum of
`rank Aₙ - rank Bₙ + rank Cₙ` vanishes; its summands vanish in all large degrees. -/
theorem finsum_neg_one_pow_finrank_eq_zero_of_exact [∀ n, Module.Finite k (A n)]
    [∀ n, Module.Finite k (C n)] (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgδ : ∀ n, Function.Exact (g (n + 1)) (δ n)) (hδf : ∀ n, Function.Exact (δ n) (f n))
    (hg : Function.Surjective (g 0)) (hA : (Function.support fun n ↦ finrank k (A n)).Finite) :
    ∑ᶠ n, (-1 : ℤ) ^ n * (finrank k (A n) - finrank k (B n) + finrank k (C n)) = 0 := by
  obtain ⟨N, hN⟩ := hA.bddAbove
  have hδ {n : ℕ} (hn : N < n) : finrank k (LinearMap.range (δ n)) = 0 :=
    Nat.eq_zero_of_le_zero <| (Submodule.finrank_le _).trans_eq <|
      by_contra fun h ↦ hn.not_ge (hN h)
  have hsum (n : ℕ) := sum_range_neg_one_pow_finrank_eq_of_exact (n := n) (fun i _ ↦ hfg i)
    (fun i _ ↦ hgδ i) (fun i _ ↦ hδf i) hg (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 2)), hsum, hδ (by lia),
    Nat.cast_zero, mul_zero]
  -- In a degree `m + 1 ≥ N + 2` the summand is the difference of the truncated sums through
  -- degrees `m + 1` and `m`, both of which vanish.
  intro n hn
  by_contra h
  rw [Finset.coe_range, Set.mem_Iio, not_lt] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : n ≠ 0)
  have := hsum (m + 1)
  rw [Finset.sum_range_succ, hsum, hδ (by lia), hδ (by lia)] at this
  exact hn (by simpa using this)

end LongExact

end TauCeti

namespace LinearMap

/-- If `g ∘ f = 0` for `f : U → V` and `g : V → A` with `g` onto, and `h : V → B` restricts along
`f` to a surjection `h ∘ f : U → B`, then `v ↦ (h v, g v)` maps `V` onto `B × A`. -/
theorem surjective_prod_of_comp_eq_zero {R U V B A : Type*} [Semiring R]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommGroup B] [AddCommMonoid A] [Module R U]
    [Module R V] [Module R B] [Module R A] {f : U →ₗ[R] V} {g : V →ₗ[R] A} {h : V →ₗ[R] B}
    (hgf : g ∘ₗ f = 0) (hhf : Function.Surjective (h ∘ₗ f)) (hg : Function.Surjective g) :
    Function.Surjective (h.prod g) := by
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := hg y
  obtain ⟨u, hu⟩ := hhf (x - h v)
  refine ⟨v + f u, ?_⟩
  rw [prod_apply, Function.prod, map_add, map_add, ← comp_apply g,
    hgf, LinearMap.zero_apply, add_zero, ← comp_apply h, hu, add_sub_cancel]

/-- If `0 → M → N → P → 0` is exact and `P` is projective, every linear map `M → Q` extends to `N`:
the map `Hom(N, Q) → Hom(M, Q)` is surjective. -/
theorem lcomp_surjective_of_exact_of_projective {R T M N P : Type*} (Q : Type*) [Semiring R]
    [Semiring T] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P] [AddCommMonoid Q] [Module R Q] [Module T Q] [SMulCommClass R T Q]
    [Module.Projective R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hf : Function.Injective f)
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Surjective (f.lcomp T Q) := by
  obtain ⟨r, hr⟩ : ∃ r, r ∘ₗ f = id :=
    ((h.split_tfae hf hg).out 1 2).1 (g.exists_rightInverse_of_surjective (range_eq_top.2 hg))
  exact fun φ ↦ ⟨φ ∘ₗ r, by rw [lcomp_apply', comp_assoc, hr, comp_id]⟩

section Dual

open Module

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- Dualizing a short exact sequence with projective quotient gives a short exact
sequence in reverse order. -/
theorem shortExact_dualMap_of_projective [Module.Projective R P] (hf : Function.Injective f)
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective g.dualMap ∧ Function.Exact g.dualMap f.dualMap ∧
      Function.Surjective f.dualMap :=
  ⟨dualMap_injective_of_surjective hg,
    by simpa only [dualMap_eq_lcomp] using h.lcomp_of_surjective R hg,
    by simpa only [dualMap_eq_lcomp] using lcomp_surjective_of_exact_of_projective R hf h hg⟩

/-- Maps identified with the transposes of a short exact sequence by linear equivalences
form a short exact sequence in reverse order when the quotient is projective. -/
theorem shortExact_of_dualMap_ladder_linearEquiv_of_projective [Module.Projective R P]
    {M' N' P' : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P'] [Module R P'] {f' : N' →ₗ[R] M'} {g' : P' →ₗ[R] N'}
    {eM : M' ≃ₗ[R] Dual R M} {eN : N' ≃ₗ[R] Dual R N} {eP : P' ≃ₗ[R] Dual R P}
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Function.Surjective g)
    (h₁ : f.dualMap ∘ₗ eN.toLinearMap = eM.toLinearMap ∘ₗ f')
    (h₂ : g.dualMap ∘ₗ eP.toLinearMap = eN.toLinearMap ∘ₗ g') :
    Function.Injective g' ∧ Function.Exact g' f' ∧ Function.Surjective f' := by
  obtain ⟨hi, he, hs⟩ := shortExact_dualMap_of_projective hf h hg
  refine ⟨.of_comp (f := eN) ?_, (Function.Exact.iff_of_ladder_linearEquiv h₂ h₁).mp he,
    .of_comp_left (f := eM) ?_ eM.injective⟩
  · rw [← LinearEquiv.coe_toLinearMap eN, ← coe_comp, ← h₂]
    exact hi.comp eP.injective
  · rw [← LinearEquiv.coe_toLinearMap eM, ← coe_comp, ← h₁]
    exact hs.comp eN.surjective

/-- **Short exactness is detected by the dual sequence.** Let `f : M → N` and `g : N → P` be linear
maps with `M` and `N` reflexive and with `P` and `M*` projective. Then `0 → P* → N* → M* → 0` is
exact if and only if `0 → M → N → P → 0` is. This applies to finitely generated projective
modules. -/
theorem shortExact_dualMap_iff [IsReflexive R M] [IsReflexive R N] [Module.Projective R P]
    [Module.Projective R (Dual R M)] :
    (Function.Injective g.dualMap ∧ Function.Exact g.dualMap f.dualMap ∧
        Function.Surjective f.dualMap) ↔
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  refine ⟨fun ⟨hg, h, hf⟩ ↦ ?_, fun ⟨hf, h, hg⟩ ↦ shortExact_dualMap_of_projective hf h hg⟩
  -- Dualize once more, and map each module to its double dual.
  have hM := bijective_dual_eval R M
  have hN := bijective_dual_eval R N
  have hP := eval_apply_injective R (V := P)
  obtain ⟨hf', h', hg'⟩ := shortExact_dualMap_of_projective hg h hf
  have hfM : f.dualMap.dualMap ∘ Dual.eval R M = Dual.eval R N ∘ f :=
    congrArg DFunLike.coe (Dual.eval_naturality f)
  have hgN : g.dualMap.dualMap ∘ Dual.eval R N = Dual.eval R P ∘ g :=
    congrArg DFunLike.coe (Dual.eval_naturality g)
  refine ⟨.of_comp (f := Dual.eval R N) ?_,
    (exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ _ _ _ (Dual.eval_naturality f)
      (Dual.eval_naturality g) hM.surjective hN hP).2 h', .of_comp_left (f := Dual.eval R P) ?_ hP⟩
  · exact hfM ▸ hf'.comp hM.injective
  · exact hgN ▸ hg'.comp hN.surjective

end Dual

section Semiring

variable {R : Type*} [Semiring R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- A linear map `f : M → N` gives the short exact sequence `0 → ker f → M → range f → 0`, by
the inclusion of the kernel and the corestriction `f.rangeRestrict`. -/
theorem exact_subtype_rangeRestrict (f : M →ₗ[R] N) :
    Function.Exact (ker f).subtype f.rangeRestrict := by
  rw [exact_iff, ker_rangeRestrict, Submodule.range_subtype]

/-- For linear maps `f : M → N` and `g : M → P`, the kernel of `g` contains that of `(f, g)` with
quotient the range of `f` on it: the inclusion `ker (f, g) → ker g` followed by the restriction of
`f` is exact. -/
theorem exact_inclusion_ker_prod (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    Function.Exact (Submodule.inclusion ((ker_prod f g).trans_le inf_le_right))
      (f ∘ₗ (ker g).subtype) := by
  rintro ⟨x, hx⟩
  constructor
  · intro h
    exact ⟨⟨x, by simp_all⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    rw [← h]
    exact (Prod.mk_eq_zero.1 (mem_ker.1 hy)).1

/-- If `(f, g) : M → N × P` is onto, then so is the restriction of `f` to the kernel of `g`. -/
theorem surjective_comp_subtype_ker {f : M →ₗ[R] N} {g : M →ₗ[R] P}
    (h : Function.Surjective (f.prod g)) : Function.Surjective (f ∘ₗ (ker g).subtype) := by
  intro y
  obtain ⟨x, hx⟩ := h (y, 0)
  exact ⟨⟨x, mem_ker.2 (congrArg Prod.snd hx)⟩, congrArg Prod.fst hx⟩

section KerComp

variable (f : M →ₗ[R] N) (g : N →ₗ[R] P)

/-- The map `ker (g ∘ f) → ker g` given by `f`. It is the second map of the exact sequence
`0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0`
of a composition, whose first map is the inclusion `Submodule.inclusion (ker_le_ker_comp f g)`. -/
def kerCompToKer : ker (g ∘ₗ f) →ₗ[R] ker g :=
  f.restrict fun _ hx ↦ by simpa using hx

@[simp]
theorem coe_kerCompToKer_apply (x : ker (g ∘ₗ f)) : (f.kerCompToKer g x : N) = f x := (rfl)

/-- The kernel–cokernel sequence of a composition is exact at `ker (g ∘ f)`. -/
theorem exact_inclusion_kerCompToKer :
    Function.Exact (Submodule.inclusion (ker_le_ker_comp f g)) (f.kerCompToKer g) := by
  rw [exact_iff]
  simp [kerCompToKer, ker_restrict, Submodule.range_inclusion]

/-- If `f` is onto, the map `ker (g ∘ f) → ker g` given by `f` is onto: the kernel–cokernel
sequence of the composition stops at `ker g`. -/
theorem surjective_kerCompToKer (hf : Function.Surjective f) :
    Function.Surjective (f.kerCompToKer g) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨x, hy⟩, Subtype.ext (coe_kerCompToKer_apply f g _)⟩

variable {Q : Type*} [AddCommMonoid Q] [Module R Q] (h : P →ₗ[R] Q)

/-- The map `ker (g ∘ f) → ker g → ker (h ∘ g)` factors through `ker (h ∘ g ∘ f)`. -/
theorem kerCompToKer_comp_inclusion :
    f.kerCompToKer (h ∘ₗ g) ∘ₗ Submodule.inclusion (ker_le_ker_comp (g ∘ₗ f) h) =
      Submodule.inclusion (ker_le_ker_comp g h) ∘ₗ f.kerCompToKer g :=
  LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- The maps `ker (h ∘ g ∘ f) → ker (h ∘ g) → ker h` compose to the map
`ker (h ∘ g ∘ f) → ker h`. -/
theorem kerCompToKer_comp_kerCompToKer :
    g.kerCompToKer h ∘ₗ f.kerCompToKer (h ∘ₗ g) = (g ∘ₗ f).kerCompToKer h :=
  LinearMap.ext fun _ ↦ Subtype.ext (by simp)

end KerComp

end Semiring

section Ring

section ProjectiveRange

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- If the range of a linear map `f : M → N` is projective, then the inclusion of `ker f` into `M`
has a left inverse: the short exact sequence `0 → ker f → M → range f → 0` splits. -/
theorem exists_leftInverse_subtype_ker_of_projective_range (f : M →ₗ[R] N)
    [Module.Projective R (range f)] : ∃ r : M →ₗ[R] ker f, r ∘ₗ (ker f).subtype = .id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id
    f.surjective_rangeRestrict
  exact (((exact_subtype_rangeRestrict f).split_tfae (ker f).injective_subtype
    f.surjective_rangeRestrict).out 1 2 rfl rfl).mp ⟨s, hs⟩

/-- If the range of a linear map `f : M → N` is projective, then `M` is projective exactly when
`ker f` is: the short exact sequence `0 → ker f → M → range f → 0` splits, so
`M ≃ ker f × range f`. -/
theorem projective_iff_projective_ker_of_projective_range (f : M →ₗ[R] N)
    [Module.Projective R (range f)] : Module.Projective R M ↔ Module.Projective R (ker f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_subtype_ker_of_projective_range f
  exact ⟨fun _ ↦ .of_split _ r hr, fun _ ↦ .of_equiv ((exact_subtype_rangeRestrict f)
    |>.splitInjectiveEquiv f.surjective_rangeRestrict ⟨r, hr⟩).val.symm⟩

end ProjectiveRange

section KerCokerComp

variable {R : Type*} [Ring R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommGroup N] [Module R N]

section KerToCoker

variable [AddCommMonoid P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)

/-- The map `ker g → N ⧸ range f` sending `y` to its class modulo the range of `f`. It is the
connecting map of the exact sequence
`0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0` of a composition. -/
def kerToCoker : ker g →ₗ[R] N ⧸ range f :=
  (range f).mkQ ∘ₗ (ker g).subtype

@[simp]
theorem kerToCoker_apply (y : ker g) : f.kerToCoker g y = Submodule.Quotient.mk (y : N) := (rfl)

/-- The kernel–cokernel sequence of a composition is exact at `ker g`. -/
theorem exact_kerCompToKer_kerToCoker :
    Function.Exact (f.kerCompToKer g) (f.kerToCoker g) := by
  rintro ⟨y, hy⟩
  simp only [kerToCoker_apply, Submodule.Quotient.mk_eq_zero, mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, by simpa using hy⟩, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The connecting map `ker (h ∘ g) → coker f` restricts to the connecting map
`ker g → coker f`. -/
theorem kerToCoker_comp_inclusion {Q : Type*} [AddCommMonoid Q] [Module R Q] (h : P →ₗ[R] Q) :
    f.kerToCoker (h ∘ₗ g) ∘ₗ Submodule.inclusion (ker_le_ker_comp g h) = f.kerToCoker g :=
  LinearMap.ext fun _ ↦ by simp

end KerToCoker

variable [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)

/-- The map `N ⧸ range f → P ⧸ range (g ∘ f)` induced by `g`. It is the fourth map of the exact
sequence `0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0` of a
composition, whose last map is `Submodule.factor (range_comp_le_range f g)`. -/
def cokerToCokerComp : N ⧸ range f →ₗ[R] P ⧸ range (g ∘ₗ f) :=
  (range f).mapQ _ g (by rw [← Submodule.map_le_iff_le_comap, ← range_comp])

@[simp]
theorem cokerToCokerComp_mk (y : N) :
    f.cokerToCokerComp g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (g y) := (rfl)

/-- The kernel–cokernel sequence of a composition is exact at `N ⧸ range f`. -/
theorem exact_kerToCoker_cokerToCokerComp :
    Function.Exact (f.kerToCoker g) (f.cokerToCokerComp g) := by
  rw [exact_iff]
  simp [kerToCoker, cokerToCokerComp, range_comp, Submodule.ker_mapQ, Submodule.comap_map_eq]

/-- An injection `g` induces an injection `coker f → coker (g ∘ f)`. -/
theorem cokerToCokerComp_injective (hg : Function.Injective g) :
    Function.Injective (f.cokerToCokerComp g) := by
  rw [← ker_eq_bot, (f.exact_kerToCoker_cokerToCokerComp g).linearMap_ker_eq]
  apply range_eq_bot.mpr
  ext x
  have hx : (x : N) = 0 := hg (by simp)
  simp [hx]

/-- The kernel–cokernel sequence of a composition is exact at `P ⧸ range (g ∘ f)`: the cokernels
form an exact sequence `N ⧸ range f → P ⧸ range (g ∘ f) → P ⧸ range g`. -/
theorem exact_cokerToCokerComp_factor :
    Function.Exact (f.cokerToCokerComp g) (Submodule.factor (range_comp_le_range f g)) := by
  rw [exact_iff]
  simp [cokerToCokerComp, Submodule.factor, Submodule.ker_mapQ, Submodule.range_mapQ]

/-! For three composable maps, the following identities describe how `cokerToCokerComp` and
`Submodule.factor` interact with the connecting maps and with each other. The corresponding
identities for kernels appear above with `kerCompToKer` and `kerToCoker`. -/

/-- The connecting map `ker h → coker (g ∘ f)` on the image of `ker (h ∘ g)` is the connecting
map `ker (h ∘ g) → coker f` followed by `coker f → coker (g ∘ f)`. -/
theorem kerToCoker_comp_kerCompToKer {Q : Type*} [AddCommMonoid Q] [Module R Q] (h : P →ₗ[R] Q) :
    (g ∘ₗ f).kerToCoker h ∘ₗ g.kerCompToKer h = f.cokerToCokerComp g ∘ₗ f.kerToCoker (h ∘ₗ g) :=
  LinearMap.ext fun _ ↦ by simp

/-- The connecting map `ker h → coker (g ∘ f)` followed by `coker (g ∘ f) → coker g` is the
connecting map `ker h → coker g`. -/
theorem factor_comp_kerToCoker {Q : Type*} [AddCommMonoid Q] [Module R Q] (h : P →ₗ[R] Q) :
    Submodule.factor (range_comp_le_range f g) ∘ₗ (g ∘ₗ f).kerToCoker h = g.kerToCoker h :=
  LinearMap.ext fun _ ↦ by simp

variable {Q : Type*} [AddCommGroup Q] [Module R Q] (h : P →ₗ[R] Q)

/-- The maps `coker f → coker (g ∘ f) → coker (h ∘ g ∘ f)` compose to the map
`coker f → coker (h ∘ g ∘ f)`. -/
theorem cokerToCokerComp_comp_cokerToCokerComp :
    (g ∘ₗ f).cokerToCokerComp h ∘ₗ f.cokerToCokerComp g = f.cokerToCokerComp (h ∘ₗ g) :=
  (Submodule.mapQ_comp _ _ _ _ _ _ _).symm

/-- The maps `coker (g ∘ f) → coker (h ∘ g ∘ f) → coker (h ∘ g)` agree with
`coker (g ∘ f) → coker g → coker (h ∘ g)`. -/
theorem factor_comp_cokerToCokerComp :
    Submodule.factor (range_comp_le_range f (h ∘ₗ g)) ∘ₗ (g ∘ₗ f).cokerToCokerComp h =
      g.cokerToCokerComp h ∘ₗ Submodule.factor (range_comp_le_range f g) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ by simp)

end KerCokerComp

end Ring

section RankNullity

open Module

universe u v in
/-- For transverse `α : X → T` and `β : Y → T`, that is, when `(ξ, η) ↦ α ξ - β η` is surjective,
the fibre product `{(ξ, η) | α ξ = β η}` has rank `rank X + rank Y - rank T`. -/
theorem finrank_ker_coprod_neg_add {k T : Type*} {X : Type u} {Y : Type v} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{max u v} k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
    [Module.Finite k X] [Module.Finite k Y] {α : X →ₗ[k] T} {β : Y →ₗ[k] T}
    (h : Function.Surjective (α.coprod (-β))) :
    finrank k (ker (α.coprod (-β))) + finrank k T = finrank k X + finrank k Y := by
  have h' := (exact_subtype_ker_map _).finrank_eq_add (Submodule.injective_subtype _) h
  have hprod := (Function.Exact.inl_snd (R := k) (M := X) (N := Y)).finrank_eq_add
    inl_injective snd_surjective
  exact h'.symm.trans hprod

universe u v in
/-- `LinearMap.finrank_ker_coprod_neg_add` in terms of given ranks: for transverse
`α : X → T` and `β : Y → T` with `rank X = x`, `rank Y = y`, `rank T = t` and `q + t = x + y`, the
fibre product `{(ξ, η) | α ξ = β η}` has rank `q`. -/
theorem finrank_ker_coprod_neg {k T : Type*} {X : Type u} {Y : Type v} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{max u v} k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
    [Module.Finite k X] [Module.Finite k Y] {α : X →ₗ[k] T} {β : Y →ₗ[k] T}
    {x y t q : ℕ} (h : Function.Surjective (α.coprod (-β))) (hx : finrank k X = x)
    (hy : finrank k Y = y) (ht : finrank k T = t) (hq : q + t = x + y) :
    finrank k (ker (α.coprod (-β))) = q := by
  have := finrank_ker_coprod_neg_add h
  omega

universe u in
/-- If `f : M → N` is onto and `ker (g ∘ f)` is finitely generated, the kernel of `g ∘ f` has rank
`rank ker f + rank ker g`, by the short exact sequence `0 → ker f → ker (g ∘ f) → ker g → 0`. -/
theorem finrank_ker_comp_of_surjective {k N P : Type*} {M : Type u} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{u} k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommMonoid P] [Module k P]
    {f : M →ₗ[k] N} (g : N →ₗ[k] P) [Module.Finite k (ker (g ∘ₗ f))]
    (hf : Function.Surjective f) :
    finrank k (ker (g ∘ₗ f)) = finrank k (ker f) + finrank k (ker g) :=
  (exact_inclusion_kerCompToKer f g).finrank_eq_add (Submodule.inclusion_injective _)
    (surjective_kerCompToKer f g hf)

universe u in
/-- If `(f, g) : M → N × P` is onto and `ker g` is finitely generated, the kernel of `g` has
rank `rank ker (f, g) + rank N`, by the short exact sequence `0 → ker (f, g) → ker g → N → 0`. -/
theorem finrank_ker_eq_of_surjective_prod {k N P : Type*} {M : Type u} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{u} k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommMonoid P] [Module k P]
    {f : M →ₗ[k] N} {g : M →ₗ[k] P} [Module.Finite k (ker g)]
    (h : Function.Surjective (f.prod g)) :
    finrank k (ker g) = finrank k (ker (f.prod g)) + finrank k N :=
  (exact_inclusion_ker_prod f g).finrank_eq_add (Submodule.inclusion_injective _)
    (surjective_comp_subtype_ker h)

section ExactChain

universe u in
/-- In an exact pair over a ring with `StrongRankCondition` and `HasRankNullity`, the rank of the
middle module is the sum of the two image ranks. Only the middle module needs to be finitely
generated. -/
theorem finrank_eq_finrank_range_add_finrank_range_of_exact {k A C : Type*} {B : Type u} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{u} k] [AddCommMonoid A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [Module.Finite k B]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : Function.Exact f g) :
    finrank k B = finrank k f.range + finrank k g.range := by
  have hr := g.finrank_range_add_finrank_ker
  rw [h.linearMap_ker_eq] at hr
  omega

universe u₁ u₂ u₃ in
/-- For four consecutive maps in an exact chain over a ring with `StrongRankCondition` and
`HasRankNullity`, the alternating rank difference of its first three modules is minus the sum of
the two endpoint kernel ranks. Only the outer two of the first three modules need to be finitely
generated. -/
theorem finrank_sub_finrank_sub_finrank_of_exact {k D E : Type*}
    {A : Type u₁} {B : Type u₂} {C : Type u₃} [Ring k] [StrongRankCondition k]
    [hRN₁ : HasRankNullity.{u₁} k] [hRN₂ : HasRankNullity.{u₂} k] [HasRankNullity.{u₃} k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module k D] [AddCommMonoid E] [Module k E]
    [Module.Finite k A] [Module.Finite k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (δ : C →ₗ[k] D) (f' : D →ₗ[k] E)
    (hfg : Function.Exact f g) (hgδ : Function.Exact g δ) (hδf : Function.Exact δ f') :
    (finrank k B : ℤ) - finrank k A - finrank k C =
      -(finrank k f.ker : ℤ) - finrank k f'.ker := by
  -- Search sees only the last rank–nullity instance. Select the universe of each source.
  have hA := by
    letI : HasRankNullity.{u₁} k := hRN₁
    exact f.finrank_range_add_finrank_ker
  have hB := by
    letI : HasRankNullity.{u₂} k := hRN₂
    exact hfg.finrank_eq_finrank_range_add_finrank_range
  have hC := g.finrank_eq_finrank_range_add_finrank_range_of_exact δ hgδ
  have hker : finrank k f'.ker = finrank k δ.range :=
    congrArg (fun S : Submodule k D ↦ finrank k S) hδf.linearMap_ker_eq
  omega

end ExactChain

universe u₂ u₃ in
/-- For a complex `V₁ --f--> V₂ --g--> V₃` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, with `coker f` and `V₃` finitely generated, the rank of its homology at `V₂`, plus
`rank V₃`, is `rank coker f + rank coker g`. The homology is written as the image of the cycles
`ker g` in the cokernel `V₂ ⧸ range f`. -/
theorem finrank_map_mkQ_ker_add_finrank {k V₁ : Type*} {V₂ : Type u₂} {V₃ : Type u₃} [Ring k]
    [StrongRankCondition k] [hRN₂ : HasRankNullity.{u₂} k] [HasRankNullity.{u₃} k]
    [AddCommMonoid V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup V₃] [Module k V₃] [Module.Finite k V₃]
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃) [Module.Finite k (V₂ ⧸ range f)] (hfg : g ∘ₗ f = 0) :
    finrank k ((ker g).map (range f).mkQ) + finrank k V₃ =
      finrank k (V₂ ⧸ range f) + finrank k (V₃ ⧸ range g) := by
  have hG := Submodule.finrank_quotient_add_finrank (range g)
  -- The cokernel of `f` lives in the universe of `V₂`, unlike the ambient module of `range g`.
  have hH := by
    letI : HasRankNullity.{u₂} k := hRN₂
    exact Submodule.finrank_quotient_add_finrank ((ker g).map (range f).mkQ)
  rw [(Submodule.quotientQuotientEquivQuotient _ _ (range_le_ker_iff.2 hfg)).finrank_eq,
    g.quotKerEquivRange.finrank_eq] at hH
  omega

section KerCokerComp

/-! Rank counts along the exact sequence
`0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0` of a composition, over
a ring with `StrongRankCondition` and `HasRankNullity`. Each needs only the module it computes to
be finitely generated. -/

universe u

variable {k : Type*} [Ring k] [StrongRankCondition k] [HasRankNullity.{u} k]

/-- The kernel of `g ∘ f` has rank `rank ker f` plus the rank of `ker (g ∘ f) → ker g`. -/
theorem finrank_ker_comp_eq_finrank_ker_add {M : Type u} {N P : Type*} [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] [AddCommMonoid P] [Module k P]
    (f : M →ₗ[k] N) (g : N →ₗ[k] P) [Module.Finite k (ker (g ∘ₗ f))] :
    finrank k (ker (g ∘ₗ f)) = finrank k (ker f) + finrank k (range (f.kerCompToKer g)) := by
  rw [finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_inclusion_kerCompToKer g),
    finrank_range_of_inj (Submodule.inclusion_injective (ker_le_ker_comp f g))]

/-- The kernel of `g` has rank the rank of `ker (g ∘ f) → ker g` plus that of the connecting
map `ker g → coker f`. -/
theorem finrank_ker_eq_finrank_range_kerCompToKer_add {M P : Type*} {N : Type u} [AddCommMonoid M]
    [Module k M] [AddCommGroup N] [Module k N] [AddCommMonoid P] [Module k P]
    (f : M →ₗ[k] N) (g : N →ₗ[k] P) [Module.Finite k (ker g)] :
    finrank k (ker g) = finrank k (range (f.kerCompToKer g)) + finrank k (range (f.kerToCoker g)) :=
  finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_kerCompToKer_kerToCoker g)

/-- The cokernel of `f` has rank the rank of the connecting map `ker g → coker f` plus that
of `coker f → coker (g ∘ f)`. -/
theorem finrank_quotient_range_eq_finrank_range_kerToCoker_add {M P : Type*} {N : Type u}
    [AddCommMonoid M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
    (f : M →ₗ[k] N) (g : N →ₗ[k] P) [Module.Finite k (N ⧸ range f)] :
    finrank k (N ⧸ range f) =
      finrank k (range (f.kerToCoker g)) + finrank k (range (f.cokerToCokerComp g)) :=
  finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_kerToCoker_cokerToCokerComp g)

/-- The cokernel of `g ∘ f` has rank the rank of `coker f → coker (g ∘ f)` plus
`rank coker g`. -/
theorem finrank_quotient_range_comp_eq_finrank_range_cokerToCokerComp_add {M N : Type*}
    {P : Type u} [AddCommMonoid M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P]
    [Module k P] (f : M →ₗ[k] N) (g : N →ₗ[k] P) [Module.Finite k (P ⧸ range (g ∘ₗ f))] :
    finrank k (P ⧸ range (g ∘ₗ f)) =
      finrank k (range (f.cokerToCokerComp g)) + finrank k (P ⧸ range g) := by
  rw [finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_cokerToCokerComp_factor g),
    range_eq_top.2 (Submodule.factor_surjective _), finrank_top]

/-- For a further map `h`, the connecting map `ker (h ∘ g) → coker f` has rank that of
`ker g → coker f` plus that of its composite with `coker f → coker (g ∘ f)`. -/
theorem finrank_range_kerToCoker_comp_eq_add {M P Q : Type*} {N : Type u} [AddCommMonoid M]
    [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] [AddCommMonoid Q]
    [Module k Q] (f : M →ₗ[k] N) (g : N →ₗ[k] P) (h : P →ₗ[k] Q)
    [Module.Finite k (range (f.kerToCoker (h ∘ₗ g)))] :
    finrank k (range (f.kerToCoker (h ∘ₗ g))) = finrank k (range (f.kerToCoker g)) +
      finrank k (range (f.cokerToCokerComp g ∘ₗ f.kerToCoker (h ∘ₗ g))) := by
  have hle : range (f.kerToCoker g) ≤ range (f.kerToCoker (h ∘ₗ g)) := by
    rw [← kerToCoker_comp_inclusion f g h, range_comp]
    exact LinearMap.map_le_range
  have hr := finrank_range_add_finrank_ker
    ((f.cokerToCokerComp g).domRestrict (range (f.kerToCoker (h ∘ₗ g))))
  rw [range_domRestrict, ← range_comp, ker_domRestrict,
    (f.exact_kerToCoker_cokerToCokerComp g).linearMap_ker_eq,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hr
  omega

end KerCokerComp

end RankNullity

end LinearMap
