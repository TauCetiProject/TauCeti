/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Injectivity, surjectivity and bijectivity of a coproduct of linear maps

The linear map `f.coprod g : M₁ × M₂ → M`, `(a, b) ↦ f a + g b`, is bijective exactly when `f`
and `g` are injective and their ranges are complementary submodules of `M`. This is the linear
algebra behind recognising an internal direct sum decomposition `M = range f ⊕ range g`, and
behind inverse-function-theorem arguments whose differential has the form `(a, b) ↦ f a + g b`.
For two vectors `a` and `b`, the map `(s, t) ↦ s • a - t • b` out of `R × R` is injective exactly
when `a` and `b` are linearly independent
(`LinearMap.injective_fst_smulRight_sub_snd_smulRight_iff`). Changing the sign of `g` affects
neither injectivity nor bijectivity of the coproduct (`LinearMap.injective_coprod_neg_iff`,
`LinearMap.bijective_coprod_neg_iff`). Over a division ring, when `dim M₁ + dim M₂ ≤ dim M`, the
coproduct is injective as soon as the two ranges span `M`
(`LinearMap.injective_coprod_of_range_sup_eq_top`).

The coproduct is onto when it can be solved slow first through a splitting `y = P y + (y - P y)`
of `M`: if `g` reaches every part `P y`, and `f` read modulo `P` reaches every part `y - P y`,
then first `f` solves the second part and then `g` the remaining first part
(`LinearMap.surjective_coprod_of_forall_exists_eq`).

In finite dimensions, an injective `g : M₂ → M` extends to a bijective coproduct for every `M₁` of
the complementary dimension (`LinearMap.exists_bijective_coprod_of_injective`).

Coproducts also produce slices adapted to a surjection. If `D : E → V` is onto, `O ≤ ker D` and
`dim E = dim V + dim O + k`, then a right inverse `R` of `D` and a linear isomorphism `j` from
`K^k` onto a complement of `O` in `ker D` give an injective `L = R.coprod j : V × K^k → E` with
`D (L (a, b)) = a` whose range is a complement of `O`
(`LinearMap.exists_prod_isCompl_of_surjective`). This is the linear algebra of a slice through a
point of a manifold that is transverse to an orbit inside a level set of a submersion.

If `D.coprod R` is onto and the range of `D` has finite codimension, then `R` maps a
finite-dimensional subspace of its source isomorphically onto a complement of the range of `D`
(`LinearMap.exists_isCompl_range_map_of_surjective_coprod`).
-/

public section

namespace LinearMap

section Coprod

variable {R M₁ M₂ M : Type*} [Semiring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M] [Module R M]

/-- The map `(a, b) ↦ f a + g b` is bijective exactly when `f` and `g` are injective and the
ranges of `f` and `g` are complementary. -/
theorem bijective_coprod_iff {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M} :
    Function.Bijective (f.coprod g) ↔
      Function.Injective f ∧ Function.Injective g ∧ IsCompl (range f) (range g) := by
  refine ⟨fun h ↦ ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_, ⟨?_, ?_⟩⟩, fun ⟨hf, hg, hc⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa using congrArg Prod.fst (h.1 (a₁ := (a, 0)) (a₂ := (b, 0)) (by simpa using hab))
  · simpa using congrArg Prod.snd (h.1 (a₁ := (0, a)) (a₂ := (0, b)) (by simpa using hab))
  · -- A common value `f a = g b` gives `f.coprod g (a, -b) = 0`, so `a = 0`.
    rw [Submodule.disjoint_def]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have ha : a = 0 := congrArg Prod.fst (h.1 (a₁ := (a, -b)) (a₂ := 0) (by simp [hb]))
    simp [ha]
  · rw [codisjoint_iff, ← range_coprod, range_eq_top]
    exact h.2
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hk : (a, b) ∈ ker (f.coprod g) := hab
    rw [ker_coprod_of_disjoint_range f g hc.disjoint] at hk
    exact Prod.ext ((injective_iff_map_eq_zero f).1 hf a hk.1)
      ((injective_iff_map_eq_zero g).1 hg b hk.2)
  · rw [← range_eq_top, range_coprod, hc.sup_eq_top]

/-- **Slow-first solution of a block equation.** Let `f : M₁ → M` and `g : M₂ → M` be the slow and
fast columns of a block operator, and `P : M → M` a linear map splitting `y = P y + (y - P y)` into
a fast and a slow part. If `g` reaches every fast part `P y`, and `f` read in the slow part reaches
every slow part `y - P y`, then `(a, b) ↦ f a + g b` is onto: first `a` solves the slow equation,
then `b` solves the fast equation for the remaining fast part. -/
theorem surjective_coprod_of_forall_exists_eq {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}
    (P : M →ₗ[R] M) (hg : ∀ y, ∃ b, g b = P y) (hf : ∀ y, ∃ a, f a - P (f a) = y - P y) :
    Function.Surjective (f.coprod g) := by
  intro y
  obtain ⟨a, ha⟩ := hf y
  obtain ⟨b, hb⟩ := hg (y - f a)
  refine ⟨(a, b), ?_⟩
  rw [coprod_apply, hb, map_sub]
  rw [← sub_eq_zero] at ha ⊢
  convert ha using 1
  abel

end Coprod

section Neg

variable {R M₁ M₂ M : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M] [Module R M]

/-- The difference coproduct `(x, y) ↦ f x - g y` of two linear maps is injective if and only if
their sum coproduct is. -/
theorem injective_coprod_neg_iff (f : M₁ →ₗ[R] M) (g : M₂ →ₗ[R] M) :
    Function.Injective (f.coprod (-g)) ↔ Function.Injective (f.coprod g) := by
  have h : ⇑(f.coprod (-g)) = ⇑(f.coprod g) ∘ (Equiv.refl M₁).prodCongr (Equiv.neg M₂) := by
    ext; simp
  rw [h, Equiv.injective_comp]

/-- The difference coproduct `(x, y) ↦ f x - g y` of two linear maps is bijective if and only if
their sum coproduct is. -/
theorem bijective_coprod_neg_iff (f : M₁ →ₗ[R] M) (g : M₂ →ₗ[R] M) :
    Function.Bijective (f.coprod (-g)) ↔ Function.Bijective (f.coprod g) := by
  have h : ⇑(f.coprod (-g)) = ⇑(f.coprod g) ∘ (Equiv.refl M₁).prodCongr (Equiv.neg M₂) := by
    ext; simp
  rw [h, Equiv.bijective_comp]

end Neg

/-- The map `(s, t) ↦ s • a - t • b` out of `R × R` is injective exactly when `a` and `b` are
linearly independent. -/
theorem injective_fst_smulRight_sub_snd_smulRight_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {a b : M} :
    Function.Injective ((fst R R R).smulRight a - (snd R R R).smulRight b) ↔
      LinearIndependent R ![a, b] := by
  refine ⟨fun h ↦ LinearIndependent.pair_iff.2 fun s t hst ↦ ?_, fun hab ↦ ?_⟩
  · have hp := h (a₁ := (s, -t)) (a₂ := 0) (by simpa [sub_eq_add_neg] using hst)
    exact ⟨congrArg Prod.fst hp, neg_eq_zero.1 (congrArg Prod.snd hp)⟩
  · refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
    have h := LinearIndependent.pair_iff.1 hab p.1 (-p.2) (by simpa [sub_eq_add_neg] using hp)
    exact Prod.ext h.1 (neg_eq_zero.1 h.2)

section Finrank

variable {K V₁ V₂ V : Type*} [DivisionRing K] [AddCommGroup V₁] [Module K V₁]
  [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
  [AddCommGroup V] [Module K V]

/-- If the ranges of `f` and `g` span `V` and `dim V₁ + dim V₂ ≤ dim V`, the map
`(a, b) ↦ f a + g b` is injective. -/
theorem injective_coprod_of_range_sup_eq_top {f : V₁ →ₗ[K] V} {g : V₂ →ₗ[K] V}
    (hdim : Module.finrank K V₁ + Module.finrank K V₂ ≤ Module.finrank K V)
    (h : range f ⊔ range g = ⊤) : Function.Injective (f.coprod g) := by
  have hs : Function.Surjective (f.coprod g) := by rwa [← range_eq_top, range_coprod]
  have : FiniteDimensional K V := .of_surjective _ hs
  rw [← Module.finrank_prod] at hdim
  exact (injective_iff_surjective_of_finrank_eq_finrank
    (hdim.antisymm (finrank_le_finrank_of_surjective hs))).2 hs

end Finrank

section DivisionRing

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup E]
  [Module K E] [FiniteDimensional K E]

/-- **Parametrizing a complement of the range of an injective map.** Let `L : V → E` be injective,
with `E` finite-dimensional, and let `N` be a finite-dimensional space with
`dim N + dim V = dim E`. Then `N` embeds as a complement of the range of `L`: the map
`(w, v) ↦ ι w + L v` is bijective for some linear `ι : N → E`. -/
theorem exists_bijective_coprod_of_injective {N : Type*} [AddCommGroup N] [Module K N]
    [FiniteDimensional K N] (L : V →ₗ[K] E) (hL : Function.Injective L)
    (hdim : Module.finrank K N + Module.finrank K V = Module.finrank K E) :
    ∃ ι : N →ₗ[K] E, Function.Bijective (ι.coprod L) := by
  obtain ⟨C, hC⟩ := (range L).exists_isCompl
  have hrank : Module.finrank K N = Module.finrank K C := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [finrank_range_of_inj hL] at h
    omega
  let f := LinearEquiv.ofFinrankEq N C hrank
  refine ⟨C.subtype ∘ₗ f.toLinearMap,
    bijective_coprod_iff.2 ⟨C.injective_subtype.comp f.injective, hL, ?_⟩⟩
  simpa [LinearEquiv.range_comp] using hC.symm

/-- **The linear algebra of a slice adapted to a surjection.** Let `D : E → V` be onto, and
`O ≤ ker D` with `dim E = dim V + dim O + k`. Then some injective `L : V × K^k → E` has
`D (L (a, b)) = a` and range a complement of `O`. -/
theorem exists_prod_isCompl_of_surjective (D : E →ₗ[K] V) (hD : Function.Surjective D)
    {O : Submodule K E} (hO : O ≤ ker D) {k : ℕ}
    (hdim : Module.finrank K E = Module.finrank K V + Module.finrank K O + k) :
    ∃ L : V × (Fin k → K) →ₗ[K] E, (∀ p, D (L p) = p.1) ∧ Function.Injective L ∧
      IsCompl O (range L) := by
  have : FiniteDimensional K V := Module.Finite.of_surjective D hD
  obtain ⟨R, hR⟩ := D.exists_rightInverse_of_surjective (range_eq_top.2 hD)
  have hDR (a : V) : D (R a) = a := LinearMap.congr_fun hR a
  -- A complement `C` of `O` inside `ker D`, identified with `K^k` by dimension.
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (O.comap (ker D).subtype)
  have hK : Module.finrank K (ker D) = Module.finrank K O + k := by
    have := D.finrank_range_add_finrank_ker
    rw [range_eq_top.2 hD, finrank_top] at this
    omega
  have hCk : Module.finrank K C = k := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [(Submodule.comapSubtypeEquivOfLe hO).finrank_eq] at this
    omega
  let e : (Fin k → K) ≃ₗ[K] C := LinearEquiv.ofFinrankEq _ _ (by simpa using hCk.symm)
  let j : (Fin k → K) →ₗ[K] E := (ker D).subtype ∘ₗ C.subtype ∘ₗ e.toLinearMap
  have hDj (b : Fin k → K) : D (j b) = 0 := (e b : ker D).property
  -- `D` recovers the first coordinate, and `j` is injective.
  have hinj : Function.Injective (R.coprod j) := by
    rw [← ker_eq_bot, ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have ha : a = 0 := by simpa [hDR, hDj] using congrArg D hab
    subst ha
    have hb : e b = 0 := by simpa [j, Subtype.ext_iff] using hab
    simp [e.map_eq_zero_iff.1 hb]
  refine ⟨R.coprod j, fun p ↦ by simp [hDR, hDj], hinj, ?_⟩
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 ?_
  · rw [finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_fin_fun, hdim]
    omega
  rw [Submodule.disjoint_def]
  rintro v hvO ⟨⟨a, b⟩, rfl⟩
  have ha : a = 0 := by simpa [hDR, hDj] using mem_ker.1 (hO hvO)
  subst ha
  have hbC : ((e b : ker D) : E) ∈ O := by simpa [j] using hvO
  have : (e b : ker D) = 0 :=
    Submodule.disjoint_def.1 hC.disjoint _ hbC (e b).property
  simp [j, this]

end DivisionRing

/-- **Finitely many additional directions complement the range.** Let `D : X → Z` be a linear map
whose range has finite codimension, and `R : Y → Z` a linear map such that every vector of `Z` is
of the form `D x + R y`. Then there is a finite-dimensional subspace `N` of `Y`, of the dimension
of the cokernel of `D`, on which `R` is injective and whose image is a complement of the range of
`D`. -/
theorem exists_isCompl_range_map_of_surjective_coprod {K X Y Z : Type*} [DivisionRing K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (D : X →ₗ[K] Z) (R : Y →ₗ[K] Z) [FiniteDimensional K (Z ⧸ range D)]
    (hR : Function.Surjective (D.coprod R)) :
    ∃ N : Submodule K Y, FiniteDimensional K N ∧
      Module.finrank K N = Module.finrank K (Z ⧸ range D) ∧
        Set.InjOn R N ∧ IsCompl (range D) (N.map R) := by
  have hc : Codisjoint (range R) (range D) := by
    rw [codisjoint_comm, codisjoint_iff, ← range_coprod, range_eq_top.2 hR]
  obtain ⟨C, hCR, hC⟩ := hc.exists_isCompl
  let e := Submodule.quotientEquivOfIsCompl _ _ hC.symm
  have : FiniteDimensional K C := e.finiteDimensional
  -- Lift `C` through `R`.
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property R.rangeRestrict (Submodule.inclusion hCR)
    R.surjective_rangeRestrict
  have hRσ (y : C) : R (σ y) = y := congrArg Subtype.val (LinearMap.congr_fun hσ y)
  have hσi : Function.Injective σ := fun y y' h ↦ Subtype.ext (by rw [← hRσ, h, hRσ])
  refine ⟨range σ, inferInstance, (finrank_range_of_inj hσi).trans e.finrank_eq.symm, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    rw [hRσ, hRσ] at h
    rw [Subtype.ext h]
  · have : (range σ).map R = C := by
      rw [← range_comp, show R ∘ₗ σ = C.subtype from LinearMap.ext hRσ, C.range_subtype]
    rw [this]
    exact hC.symm

end LinearMap
