/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.End.Fitting.Basic

/-!
# Stable endomorphisms

An endomorphism `T` of a module `M` over a ring is **stable** (`Module.End.IsStable`) if for some
`c ≠ 0` the module splits as `M = ker (T ^ c) ⊕ range (T ^ c)`. Equivalently, `M = ker (T ^ c) ⊕ I`
for some submodule `I` on which `T` is a bijection (`Module.End.isStable_iff_bijOn`). Then `I` is
the *stable range* `⨅ n, range (T ^ n)`, `ker (T ^ c)` is the *stable kernel*
`⨆ n, ker (T ^ n)`, and neither depends on `c`. Every endomorphism of a module of finite length
is stable by Fitting's lemma, but stability makes sense, and is preserved by the usual
constructions, without finiteness assumptions. This is the setting in which the ordinary part of
a smooth representation with respect to a Hecke operator `T` is formed: it is the localization
`M[T⁻¹]`, and for stable `T` this localization is a direct summand of `M`.

Here `M[T⁻¹]` is the *iterate colimit* `Module.End.IterateColimit T`, the direct limit of
`M → M → M → ⋯` along `T`, with canonical map `Module.End.IterateColimit.of T`. The kernel of
the canonical map is the stable kernel (`Module.End.IterateColimit.ker_of`), and for stable `T`
it maps the stable range isomorphically onto `M[T⁻¹]` (`Module.End.IsStable.iterateColimitEquiv`).

## Main definitions

* `Module.End.IsStable`: stability of an endomorphism.
* `Module.End.IterateColimit T`: the direct limit `M[T⁻¹]` of `M` along `T`.
* `Module.End.IsStable.iterateColimitEquiv`: for stable `T`, the stable range of `T` is `M[T⁻¹]`.

## Main results

* `Module.End.isStable_iff_bijOn`, `Module.End.isStable_iff_eventually_isCompl`: characterizations
  of stability.
* `Module.End.IsStable.isCompl_iSup_ker_pow_iInf_range_pow`,
  `Module.End.IsStable.bijOn_iInf_range_pow`: a stable endomorphism splits the module into its
  stable kernel and its stable range, and is a bijection of the latter.
* `Module.End.isStable_zero`, `Module.End.isStable_of_isUnit`,
  `Module.End.isStable_of_isNilpotent`, `Module.End.isStable_of_isArtinian_of_isNoetherian`:
  examples of stable endomorphisms.
* `Module.End.map_iSup_ker_pow_le`, `Module.End.map_iInf_range_pow_le`: equivariant maps preserve
  stable kernels and stable ranges.
* `Module.End.IsStable.restrict_ker`, `Module.End.IsStable.mapQ_range`: stability passes to the
  kernel and the cokernel of an equivariant map between stable endomorphisms.
* `Module.End.isStable_piMap`: a product of endomorphisms with complementary kernels and ranges
  of their `c`-th powers, for a common `c ≠ 0`, is stable.
* `Module.End.IsStable.lcomp`, `Module.End.IsStable.iSup_ker_pow_lcomp`,
  `Module.End.IsStable.iInf_range_pow_lcomp`: for stable `T`, precomposition by `T` on
  `M →ₗ[R] D` is stable; its stable kernel consists of the maps vanishing on the stable range of
  `T`, and its stable range of the maps vanishing on the stable kernel of `T`.
* `Module.End.IsStable.bijective_iterateColimitOf_comp_subtype`: for stable `T`, the canonical map
  `M → M[T⁻¹]` restricts to a bijection on the stable range.

The iterate colimit follows the ring version `RingHom.IterateColimit`.

## References

* D. Helm, *The Bernstein center of the category of smooth `W(k)[GL_n(F)]`-modules*, Forum Math.
  Sigma 4 (2016), Definition 11.9 and Lemma 11.10.
* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Finiteness for Hecke algebras of `p`-adic
  groups*, J. Amer. Math. Soc. 37 (2024), §4, observations following Corollary 4.6.
-/

public section

open LinearMap
open Filter (atTop)

namespace Module.End

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {T : Module.End R M} {S : Module.End R N} {K I : Submodule R M} {c : ℕ}

/-- An endomorphism `T` of a module `M` is **stable** if for some `c ≠ 0` the module is the direct
sum of the kernel and the range of `T ^ c`. Equivalently (`Module.End.isStable_iff_bijOn`),
`M = ker (T ^ c) ⊕ I` for some `c ≠ 0` and some submodule `I` on which `T` is a bijection. -/
def IsStable (T : Module.End R M) : Prop :=
  ∃ c ≠ 0, IsCompl (ker (T ^ c)) (range (T ^ c))

/-- Unfolds `Module.End.IsStable`. -/
theorem isStable_iff : T.IsStable ↔ ∃ c ≠ 0, IsCompl (ker (T ^ c)) (range (T ^ c)) := by
  rw [IsStable]

/-- If `T` maps a submodule onto itself, so does every power of `T`. -/
theorem map_pow_eq_self (hI : I.map T = I) (n : ℕ) : I.map (T ^ n) = I := by
  induction n with
  | zero => rw [pow_zero, one_eq_id, Submodule.map_id]
  | succ n ih => rw [pow_succ, mul_eq_comp, Submodule.map_comp, hI, ih]

/-- If `T` maps a submodule `I` into itself and is injective on it, so is every power of `T`. -/
theorem disjoint_ker_pow (hI : I.map T ≤ I) (hd : Disjoint I (ker T)) (n : ℕ) :
    Disjoint I (ker (T ^ n)) := by
  induction n with
  | zero => simp [one_eq_id]
  | succ n ih =>
    refine Submodule.disjoint_def.2 fun x hx hTx ↦ ?_
    have hTxI : T x ∈ I := hI (Submodule.mem_map_of_mem hx)
    have hTx' : T x ∈ ker (T ^ n) := by
      rwa [mem_ker, ← mul_apply_eq_comp, ← pow_succ]
    exact Submodule.disjoint_def.1 hd x hx (Submodule.disjoint_def.1 ih _ hTxI hTx')

/-- If `M = K + I` with `T ^ c` killing `K` and `T` mapping `I` onto itself, then `I` is the range
of `T ^ c`. -/
theorem range_pow_eq_of_codisjoint (hKI : Codisjoint K I) (hK : K ≤ ker (T ^ c))
    (hI : I.map T = I) : range (T ^ c) = I := by
  rw [range_eq_map, ← codisjoint_iff.1 hKI, Submodule.map_sup, map_pow_eq_self hI,
    le_ker_iff_map.1 hK, bot_sup_eq]

/-- If `M = K + I` with `T ^ c` killing `K` and `T` injective on the `T`-stable submodule `I`, then
`K` is the kernel of `T ^ c`. -/
theorem ker_pow_eq_of_codisjoint (hKI : Codisjoint K I) (hK : K ≤ ker (T ^ c))
    (hI : I.map T ≤ I) (hd : Disjoint I (ker T)) : ker (T ^ c) = K := by
  refine le_antisymm (fun x hx ↦ ?_) hK
  obtain ⟨k, i, hk, hi, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hKI x
  have hi' : i ∈ ker (T ^ c) := by
    rwa [mem_ker, map_add, mem_ker.1 (hK hk), zero_add] at hx
  rw [Submodule.disjoint_def.1 (disjoint_ker_pow hI hd c) i hi hi', add_zero]
  exact hk

/-- The stable kernel `⨆ k, ker (T ^ k)` of `T` is the summand `K` of a decomposition
`M = K + I` with `T ^ c` killing `K` and `T` bijective on `I`. -/
theorem iSup_ker_pow_eq_of_codisjoint (hKI : Codisjoint K I) (hK : K ≤ ker (T ^ c))
    (hI : I.map T = I) (hd : Disjoint I (ker T)) : ⨆ k, ker (T ^ k) = K := by
  have hge : ∀ n, c ≤ n → ker (T ^ n) = K := fun n hn ↦
    ker_pow_eq_of_codisjoint hKI (hK.trans (T.iterateKer.monotone hn)) hI.le hd
  refine le_antisymm (iSup_le fun k ↦ ?_) (hge c le_rfl ▸ le_iSup (fun k ↦ ker (T ^ k)) c)
  exact (T.iterateKer.monotone (le_max_left k c)).trans (hge _ (le_max_right k c)).le

/-- The stable range `⨅ k, range (T ^ k)` of `T` is the summand `I` of a decomposition
`M = K + I` with `T ^ c` killing `K` and `T` mapping `I` onto itself. -/
theorem iInf_range_pow_eq_of_codisjoint (hKI : Codisjoint K I) (hK : K ≤ ker (T ^ c))
    (hI : I.map T = I) : ⨅ k, range (T ^ k) = I := by
  have hge : ∀ n, c ≤ n → range (T ^ n) = I := fun n hn ↦
    range_pow_eq_of_codisjoint hKI (hK.trans (T.iterateKer.monotone hn)) hI
  refine le_antisymm ((iInf_le _ c).trans (hge c le_rfl).le) (le_iInf fun k ↦ ?_)
  exact (hge _ (le_max_right k c)).symm.le.trans (T.iterateRange.monotone (le_max_left k c))

/-- A criterion for stability: `M = K + I` for a submodule `K` killed by some `T ^ c` with
`c ≠ 0` and a submodule `I` on which `T` is a bijection. The sum is then direct. -/
theorem isStable_of_codisjoint (hc : c ≠ 0) (hKI : Codisjoint K I) (hK : K ≤ ker (T ^ c))
    (hI : I.map T = I) (hd : Disjoint I (ker T)) : T.IsStable :=
  ⟨c, hc, by
    rw [ker_pow_eq_of_codisjoint hKI hK hI.le hd, range_pow_eq_of_codisjoint hKI hK hI]
    exact ⟨(disjoint_ker_pow hI.le hd c).symm.mono_left hK, hKI⟩⟩

/-- The range of `T ^ c` is mapped onto itself by `T` once it is complementary to the kernel of
`T ^ c`, for `c ≠ 0`. -/
theorem map_range_pow_eq_of_isCompl (hc : c ≠ 0) (h : IsCompl (ker (T ^ c)) (range (T ^ c))) :
    (range (T ^ c)).map T = range (T ^ c) := by
  rw [← range_comp, ← mul_eq_comp, ← pow_succ']
  refine le_antisymm ?_ ?_
  · rw [pow_succ, mul_eq_comp]
    exact range_comp_le_range _ _
  · calc range (T ^ c) = range (T ^ (c + 1 + (c - 1))) := by
          rw [range_eq_map, ← h.sup_eq_top, Submodule.map_sup, le_ker_iff_map.1 le_rfl,
            bot_sup_eq, ← range_comp, ← mul_eq_comp, ← pow_add]
          congr 2
          omega
      _ ≤ range (T ^ (c + 1)) := by
          rw [pow_add, mul_eq_comp]
          exact range_comp_le_range _ _

/-- For `c ≠ 0`, `T` is injective on the range of `T ^ c` once it is complementary to the kernel
of `T ^ c`. -/
theorem disjoint_range_pow_ker_of_isCompl (hc : c ≠ 0)
    (h : IsCompl (ker (T ^ c)) (range (T ^ c))) : Disjoint (range (T ^ c)) (ker T) :=
  h.symm.disjoint.mono_right fun _ hx ↦ pow_map_zero_of_le (Nat.one_le_iff_ne_zero.2 hc)
    (by rwa [pow_one])

/-- A submodule is mapped bijectively onto itself by `T` exactly when `T` maps it onto itself and
is injective on it. -/
theorem bijOn_iff_map_eq_and_disjoint :
    Set.BijOn T I I ↔ I.map T = I ∧ Disjoint I (ker T) := by
  refine ⟨fun h ↦ ⟨SetLike.coe_injective (by rw [Submodule.map_coe]; exact h.image_eq),
    disjoint_ker_iff_injOn.2 h.injOn⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have := (disjoint_ker_iff_injOn.1 h₂).bijOn_image
  rwa [← Submodule.map_coe, h₁] at this

/-- Stability in terms of an arbitrary decomposition `M = K ⊕ I` with `K` killed by a power of
`T` and `T` bijective on `I`. -/
theorem isStable_iff_exists_isCompl : T.IsStable ↔ ∃ c ≠ 0, ∃ K I : Submodule R M,
    IsCompl K I ∧ K ≤ ker (T ^ c) ∧ Set.BijOn T I I := by
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, _, _, h, le_rfl, bijOn_iff_map_eq_and_disjoint.2
    ⟨map_range_pow_eq_of_isCompl hc h, disjoint_range_pow_ker_of_isCompl hc h⟩⟩, ?_⟩
  rintro ⟨c, hc, K, I, hKI, hK, hI⟩
  rw [bijOn_iff_map_eq_and_disjoint] at hI
  exact isStable_of_codisjoint hc hKI.codisjoint hK hI.1 hI.2

/-- **Stability** in the form `M = ker (T ^ c) ⊕ I` for some `c ≠ 0` and some submodule `I` on
which `T` is a bijection. -/
theorem isStable_iff_bijOn : T.IsStable ↔
    ∃ c ≠ 0, ∃ I : Submodule R M, IsCompl (ker (T ^ c)) I ∧ Set.BijOn T I I := by
  rw [isStable_iff_exists_isCompl]
  refine ⟨fun ⟨c, hc, K, I, hKI, hK, hI⟩ ↦ ⟨c, hc, I, ?_, hI⟩,
    fun ⟨c, hc, I, hKI, hI⟩ ↦ ⟨c, hc, _, I, hKI, le_rfl, hI⟩⟩
  rw [bijOn_iff_map_eq_and_disjoint] at hI
  rwa [ker_pow_eq_of_codisjoint hKI.codisjoint hK hI.1.le hI.2]

namespace IsStable

/-- A stable endomorphism splits the module, at every sufficiently large power `T ^ n`, into the
kernel and the range of `T ^ n`. -/
theorem eventually_isCompl (h : T.IsStable) :
    ∀ᶠ n in atTop, IsCompl (ker (T ^ n)) (range (T ^ n)) := by
  obtain ⟨c, hc, h⟩ := h
  have hI := map_range_pow_eq_of_isCompl hc h
  have hd := disjoint_range_pow_ker_of_isCompl hc h
  refine Filter.eventually_atTop.2 ⟨c, fun n hn ↦ ?_⟩
  have hK := T.iterateKer.monotone hn
  rwa [ker_pow_eq_of_codisjoint h.codisjoint hK hI.le hd,
    range_pow_eq_of_codisjoint h.codisjoint hK hI]

/-- For a stable endomorphism the kernels of the powers stabilise at the stable kernel. -/
theorem eventually_iSup_ker_pow_eq (h : T.IsStable) :
    ∀ᶠ n in atTop, ⨆ m, ker (T ^ m) = ker (T ^ n) := by
  obtain ⟨c, hc, h⟩ := h
  refine Filter.eventually_atTop.2 ⟨c, fun n hn ↦ ?_⟩
  have hI := map_range_pow_eq_of_isCompl hc h
  have hd := disjoint_range_pow_ker_of_isCompl hc h
  rw [iSup_ker_pow_eq_of_codisjoint h.codisjoint le_rfl hI hd,
    ker_pow_eq_of_codisjoint h.codisjoint (T.iterateKer.monotone hn) hI.le hd]

/-- For a stable endomorphism the ranges of the powers stabilise at the stable range. -/
theorem eventually_iInf_range_pow_eq (h : T.IsStable) :
    ∀ᶠ n in atTop, ⨅ m, range (T ^ m) = range (T ^ n) := by
  obtain ⟨c, hc, h⟩ := h
  refine Filter.eventually_atTop.2 ⟨c, fun n hn ↦ ?_⟩
  have hI := map_range_pow_eq_of_isCompl hc h
  rw [iInf_range_pow_eq_of_codisjoint h.codisjoint le_rfl hI,
    range_pow_eq_of_codisjoint h.codisjoint (T.iterateKer.monotone hn) hI]

/-- A stable endomorphism has a power `T ^ c`, `c ≠ 0`, whose kernel is the stable kernel and
whose range is the stable range. -/
theorem exists_ker_pow_eq_iSup_and_range_pow_eq_iInf (h : T.IsStable) :
    ∃ c ≠ 0, ker (T ^ c) = ⨆ m, ker (T ^ m) ∧ range (T ^ c) = ⨅ m, range (T ^ m) := by
  obtain ⟨c, hc⟩ := (h.eventually_iSup_ker_pow_eq.and h.eventually_iInf_range_pow_eq).and
    (Filter.eventually_ne_atTop 0) |>.exists
  exact ⟨c, hc.2, hc.1.1.symm, hc.1.2.symm⟩

/-- The **decomposition of a stable endomorphism**: the module is the direct sum of the stable
kernel `⨆ n, ker (T ^ n)` and the stable range `⨅ n, range (T ^ n)`. -/
theorem isCompl_iSup_ker_pow_iInf_range_pow (h : T.IsStable) :
    IsCompl (⨆ n, ker (T ^ n)) (⨅ n, range (T ^ n)) := by
  obtain ⟨n, ⟨h₁, h₂⟩, h₃⟩ := ((h.eventually_iSup_ker_pow_eq.and
    h.eventually_iInf_range_pow_eq).and h.eventually_isCompl).exists
  rwa [h₁, h₂]

/-- A stable endomorphism maps its stable range onto itself. -/
theorem map_iInf_range_pow (h : T.IsStable) :
    (⨅ n, range (T ^ n)).map T = ⨅ n, range (T ^ n) := by
  obtain ⟨c, hc, h⟩ := h
  rw [iInf_range_pow_eq_of_codisjoint h.codisjoint le_rfl (map_range_pow_eq_of_isCompl hc h)]
  exact map_range_pow_eq_of_isCompl hc h

/-- A stable endomorphism is injective on its stable range. -/
theorem disjoint_iInf_range_pow_ker (h : T.IsStable) :
    Disjoint (⨅ n, range (T ^ n)) (ker T) := by
  obtain ⟨c, hc, h⟩ := h
  rw [iInf_range_pow_eq_of_codisjoint h.codisjoint le_rfl (map_range_pow_eq_of_isCompl hc h)]
  exact disjoint_range_pow_ker_of_isCompl hc h

/-- A stable endomorphism is a bijection of its stable range. -/
theorem bijOn_iInf_range_pow (h : T.IsStable) :
    Set.BijOn T (⨅ n, range (T ^ n) : Submodule R M) (⨅ n, range (T ^ n) : Submodule R M) :=
  bijOn_iff_map_eq_and_disjoint.2 ⟨h.map_iInf_range_pow, h.disjoint_iInf_range_pow_ker⟩

/-- A stable endomorphism restricts to a bijection of its stable range. -/
theorem bijective_restrict_iInf_range_pow (h : T.IsStable)
    (hm : ∀ x ∈ ⨅ n, range (T ^ n), T x ∈ ⨅ n, range (T ^ n) := fun _ hx ↦
      h.map_iInf_range_pow.le (Submodule.mem_map_of_mem hx)) :
    Function.Bijective (T.restrict hm) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · exact Submodule.disjoint_def.1 h.disjoint_iInf_range_pow_ker _ x.property
      (congr_arg Subtype.val hx)
  · obtain ⟨z, hz, hzy⟩ := h.map_iInf_range_pow.ge y.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩

end IsStable

/-- Stability is the eventual complementarity of the kernels and ranges of the powers. -/
theorem isStable_iff_eventually_isCompl :
    T.IsStable ↔ ∀ᶠ n in atTop, IsCompl (ker (T ^ n)) (range (T ^ n)) :=
  ⟨IsStable.eventually_isCompl, fun h ↦
    (h.and (Filter.eventually_ne_atTop 0)).exists.imp fun _ h ↦ ⟨h.2, h.1⟩⟩

/-- The zero endomorphism is stable, with stable range `⊥`. -/
@[simp]
theorem isStable_zero : (0 : Module.End R M).IsStable :=
  ⟨1, one_ne_zero, by simpa using isCompl_top_bot⟩

/-- An automorphism is stable, with stable kernel `⊥`. -/
theorem isStable_of_isUnit (hT : IsUnit T) : T.IsStable :=
  ⟨1, one_ne_zero, by
    rw [pow_one, ker_eq_bot.2 ((isUnit_iff _).1 hT).1,
      range_eq_top.2 ((isUnit_iff _).1 hT).2]
    exact isCompl_bot_top⟩

/-- The identity is stable, with stable kernel `⊥`. -/
@[simp]
theorem isStable_one : (1 : Module.End R M).IsStable :=
  isStable_of_isUnit isUnit_one

/-- A nilpotent endomorphism is stable, with stable range `⊥`. -/
theorem isStable_of_isNilpotent (hT : IsNilpotent T) : T.IsStable := by
  obtain ⟨n, hn⟩ := hT
  refine ⟨n + 1, n.succ_ne_zero, ?_⟩
  rw [pow_succ, hn, zero_mul, ker_zero, range_zero]
  exact isCompl_top_bot

/-- Every endomorphism of a module of finite length is stable: this is the Fitting
decomposition. -/
theorem isStable_of_isArtinian_of_isNoetherian [IsArtinian R M] [IsNoetherian R M]
    (T : Module.End R M) : T.IsStable :=
  isStable_iff_eventually_isCompl.2 T.eventually_isCompl_ker_pow_range_pow

/-! ### Equivariant maps, kernels and cokernels -/

section Equivariant

variable {f : M →ₗ[R] N}

/-- A linear map intertwining `T` and `S` maps the stable kernel of `T` into that of `S`. -/
theorem map_iSup_ker_pow_le (hf : S ∘ₗ f = f ∘ₗ T) :
    (⨆ n, ker (T ^ n)).map f ≤ ⨆ n, ker (S ^ n) := by
  rw [Submodule.map_iSup]
  refine iSup_mono fun n x ⟨y, hy, hx⟩ ↦ ?_
  rw [mem_ker, ← hx, ← comp_apply, commute_pow_left_of_commute hf, comp_apply, mem_ker.1 hy,
    map_zero]

/-- A linear map intertwining `T` and `S` maps the stable range of `T` into that of `S`. -/
theorem map_iInf_range_pow_le (hf : S ∘ₗ f = f ∘ₗ T) :
    (⨅ n, range (T ^ n)).map f ≤ ⨅ n, range (S ^ n) := by
  refine le_iInf fun n ↦ (Submodule.map_mono (iInf_le _ n)).trans ?_
  rw [← range_comp, ← commute_pow_left_of_commute hf, range_comp]
  exact map_le_range

/-- An element of the stable kernel of a stable `S` that lies in its stable range is zero. -/
private theorem eq_zero_of_mem_iSup_of_mem_iInf (hS : S.IsStable) {y : N}
    (hy₁ : y ∈ ⨆ n, ker (S ^ n)) (hy₂ : y ∈ ⨅ n, range (S ^ n)) : y = 0 :=
  (Submodule.disjoint_def.1 hS.isCompl_iSup_ker_pow_iInf_range_pow.disjoint) y hy₁ hy₂

/-- **Stability passes to kernels.** If `f` intertwines stable endomorphisms `T` and `S`, then
the restriction of `T` to the kernel of `f` is stable. -/
theorem IsStable.restrict_ker (hT : T.IsStable) (hS : S.IsStable) (hf : S ∘ₗ f = f ∘ₗ T)
    (h : ∀ x ∈ ker f, T x ∈ ker f) : IsStable (T.restrict h) := by
  obtain ⟨c, hc, hK, -⟩ := hT.exists_ker_pow_eq_iSup_and_range_pow_eq_iInf
  set K := ⨆ n, ker (T ^ n)
  set I := ⨅ n, range (T ^ n)
  have hKI := hT.isCompl_iSup_ker_pow_iInf_range_pow
  have hfK := map_iSup_ker_pow_le hf
  have hfI := map_iInf_range_pow_le hf
  have hcomm : ∀ x, S (f x) = f (T x) := fun x ↦ congr($hf x)
  refine isStable_of_codisjoint (K := K.comap (ker f).subtype) (I := I.comap (ker f).subtype) hc
    ?_ ?_ ?_ ?_
  · refine Submodule.codisjoint_iff_exists_add_eq.2 fun x ↦ ?_
    obtain ⟨k, i, hk, hi, hx⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hKI.codisjoint x
    have hsum : f k + f i = 0 := by
      rw [← map_add, hx]
      exact x.property
    have hfk : f k = 0 := eq_zero_of_mem_iSup_of_mem_iInf hS (hfK (Submodule.mem_map_of_mem hk))
      (by
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact neg_mem (hfI (Submodule.mem_map_of_mem hi)))
    have hfi : f i = 0 := by rwa [hfk, zero_add] at hsum
    exact ⟨⟨k, hfk⟩, ⟨i, hfi⟩, hk, hi, Subtype.ext hx⟩
  · intro x hx
    rw [mem_ker, pow_restrict]
    exact Subtype.ext (hK ▸ hx : (x : M) ∈ ker (T ^ c))
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact hT.map_iInf_range_pow.le (Submodule.mem_map_of_mem hx)
    · obtain ⟨z, hz, hzx⟩ := hT.map_iInf_range_pow.ge hx
      have hfz : f z = 0 := Submodule.disjoint_def.1 hS.disjoint_iInf_range_pow_ker _
        (hfI (Submodule.mem_map_of_mem hz)) (by rw [mem_ker, hcomm, hzx]; exact x.property)
      exact ⟨⟨z, hfz⟩, hz, Subtype.ext hzx⟩
  · refine Submodule.disjoint_def.2 fun x hx hx' ↦ Subtype.ext ?_
    exact Submodule.disjoint_def.1 hT.disjoint_iInf_range_pow_ker _ hx
      (congr_arg Subtype.val (mem_ker.1 hx'))

/-- **Stability passes to cokernels.** If `f` intertwines stable endomorphisms `T` and `S`, then
the endomorphism of the cokernel of `f` induced by `S` is stable. -/
theorem IsStable.mapQ_range (hT : T.IsStable) (hS : S.IsStable) (hf : S ∘ₗ f = f ∘ₗ T)
    (h : range f ≤ (range f).comap S) : IsStable ((range f).mapQ (range f) S h) := by
  obtain ⟨c, hc, hK, -⟩ := hS.exists_ker_pow_eq_iSup_and_range_pow_eq_iInf
  have hKIM := hT.isCompl_iSup_ker_pow_iInf_range_pow
  have hKIN := hS.isCompl_iSup_ker_pow_iInf_range_pow
  have hfK := map_iSup_ker_pow_le hf
  have hfI := map_iInf_range_pow_le hf
  have hcomm : ∀ x, S (f x) = f (T x) := fun x ↦ congr($hf x)
  refine isStable_of_codisjoint (K := (⨆ n, ker (S ^ n)).map (range f).mkQ)
    (I := (⨅ n, range (S ^ n)).map (range f).mkQ) hc ?_ ?_ ?_ ?_
  · rw [codisjoint_iff, ← Submodule.map_sup, hKIN.sup_eq_top, Submodule.map_top,
      Submodule.range_mkQ]
  · rintro _ ⟨k, hk, rfl⟩
    rw [mem_ker, ← Submodule.mapQ_pow, Submodule.mkQ_apply, Submodule.mapQ_apply,
      mem_ker.1 (hK ▸ hk : k ∈ ker (S ^ c)), Submodule.Quotient.mk_zero]
  · rw [← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp, hS.map_iInf_range_pow]
  · refine Submodule.disjoint_def.2 fun x hx hx' ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hx
    rw [mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
    obtain ⟨m, hm⟩ := hx'
    obtain ⟨mk, mi, hmk, hmi, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hKIM.codisjoint m
    have h0 : f mk = 0 := by
      refine eq_zero_of_mem_iSup_of_mem_iInf hS (hfK ⟨mk, hmk, rfl⟩) ?_
      rw [show f mk = S i - f mi by rw [← hm, map_add]; abel]
      exact sub_mem (hS.map_iInf_range_pow.le ⟨i, hi, rfl⟩) (hfI ⟨mi, hmi, rfl⟩)
    obtain ⟨z, hz, rfl⟩ := hT.map_iInf_range_pow.ge hmi
    have hiz : i - f z = 0 := by
      refine Submodule.disjoint_def.1 hS.disjoint_iInf_range_pow_ker _
        (sub_mem hi (hfI ⟨z, hz, rfl⟩)) ?_
      rw [mem_ker, map_sub, ← hm, hcomm, map_add, h0, zero_add, sub_self]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨z, (sub_eq_zero.1 hiz).symm⟩

end Equivariant


/-! ### Products -/

section Pi

variable {ι : Type*} {φ : ι → Type*} [∀ i, AddCommGroup (φ i)] [∀ i, Module R (φ i)]

/-- The powers of a componentwise endomorphism of a product are componentwise. -/
theorem _root_.LinearMap.piMap_pow (T : ∀ i, Module.End R (φ i)) (n : ℕ) :
    piMap T ^ n = piMap fun i ↦ T i ^ n := by
  induction n with
  | zero => exact LinearMap.ext fun x ↦ funext fun i ↦ by simp [one_eq_id]
  | succ n ih =>
    rw [pow_succ, ih]
    exact LinearMap.ext fun x ↦ funext fun i ↦ by simp [pow_succ]

/-- **Stability of products.** If the kernel and the range of `T i ^ c` are complementary for
every `i`, with a common exponent `c`, the same holds for the componentwise endomorphism of the
product. -/
theorem isCompl_ker_pow_range_pow_piMap {T : ∀ i, Module.End R (φ i)}
    (h : ∀ i, IsCompl (ker (T i ^ c)) (range (T i ^ c))) :
    IsCompl (ker (piMap T ^ c)) (range (piMap T ^ c)) := by
  rw [piMap_pow]
  refine ⟨Submodule.disjoint_def.2 fun x hx ⟨y, hy⟩ ↦ funext fun i ↦ ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun x ↦ ?_⟩
  · exact Submodule.disjoint_def.1 (h i).disjoint (x i) (congr_fun (mem_ker.1 hx) i)
      ⟨y i, congr_fun hy i⟩
  · choose k r hk hr hkr using fun i ↦
      Submodule.codisjoint_iff_exists_add_eq.1 (h i).codisjoint (x i)
    choose y hy using hr
    exact ⟨k, r, mem_ker.2 (funext hk), ⟨y, funext hy⟩, funext hkr⟩

/-- A product of stable endomorphisms with a common exponent is stable. -/
theorem isStable_piMap {T : ∀ i, Module.End R (φ i)} (hc : c ≠ 0)
    (h : ∀ i, IsCompl (ker (T i ^ c)) (range (T i ^ c))) : IsStable (piMap T) :=
  ⟨c, hc, isCompl_ker_pow_range_pow_piMap h⟩

end Pi

end Ring

/-! ### Linear maps out of the module -/

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : Module.End R M}
  (D : Type*) [AddCommGroup D] [Module R D]

/-- The powers of precomposition by `T` are the precompositions by the powers of `T`. -/
theorem _root_.LinearMap.lcomp_pow (T : Module.End R M) (n : ℕ) :
    lcomp R D T ^ n = lcomp R D (T ^ n) := by
  induction n with
  | zero => exact LinearMap.ext fun g ↦ by rw [pow_zero, pow_zero, one_eq_id, one_eq_id,
      lcomp_apply', id_apply, comp_id]
  | succ n ih => exact LinearMap.ext fun g ↦ by rw [pow_succ, mul_apply_eq_comp, ih,
      lcomp_apply', lcomp_apply', lcomp_apply', pow_succ', mul_eq_comp, comp_assoc]

/-- For stable `T`, a linear map vanishing on the stable kernel of `T` is the precomposition by
`T` of a linear map vanishing on the stable kernel. -/
private theorem IsStable.exists_comp_eq (hT : T.IsStable) {g : M →ₗ[R] D}
    (hg : ∀ x ∈ ⨆ n, ker (T ^ n), g x = 0) :
    ∃ h : M →ₗ[R] D, (∀ x ∈ ⨆ n, ker (T ^ n), h x = 0) ∧ h ∘ₗ T = g := by
  have hKI := hT.isCompl_iSup_ker_pow_iInf_range_pow
  -- invert `T` on the stable range and extend by zero on the stable kernel
  let e := LinearEquiv.ofBijective _ hT.bijective_restrict_iInf_range_pow
  refine ⟨ofIsCompl hKI 0 (g ∘ₗ (⨅ n, range (T ^ n)).subtype ∘ₗ e.symm.toLinearMap),
    fun x hx ↦ ofIsCompl_apply_left hKI ⟨x, hx⟩, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨k, i, hk, hi, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hKI.codisjoint x
  have hTi : T i = (e ⟨i, hi⟩ : M) := rfl
  rw [comp_apply, map_add, map_add, map_add, hg k hk, zero_add,
    ofIsCompl_apply_left hKI ⟨T k, T.mapsTo_iSup_ker_pow hk⟩, LinearMap.zero_apply, zero_add,
    hTi, ofIsCompl_apply_right hKI (e ⟨i, hi⟩)]
  simp

/-- For stable `T`, the maps `M →ₗ[R] D` vanishing on the stable range of `T` and those vanishing
on the stable kernel of `T` satisfy the hypotheses of `Module.End.isStable_of_codisjoint` for
precomposition by `T`. -/
private theorem IsStable.lcomp_aux (hT : T.IsStable) :
    ∃ c ≠ 0, Codisjoint (ker (lcomp R D (⨅ n, range (T ^ n)).subtype))
      (ker (lcomp R D (⨆ n, ker (T ^ n)).subtype)) ∧
      ker (lcomp R D (⨅ n, range (T ^ n)).subtype) ≤ ker (lcomp R D T ^ c) ∧
      (ker (lcomp R D (⨆ n, ker (T ^ n)).subtype)).map (lcomp R D T) =
        ker (lcomp R D (⨆ n, ker (T ^ n)).subtype) ∧
      Disjoint (ker (lcomp R D (⨆ n, ker (T ^ n)).subtype)) (ker (lcomp R D T)) := by
  obtain ⟨c, hc, -, hI⟩ := hT.exists_ker_pow_eq_iSup_and_range_pow_eq_iInf
  set K := ⨆ n, ker (T ^ n)
  set I := ⨅ n, range (T ^ n)
  have hKI : IsCompl K I := hT.isCompl_iSup_ker_pow_iInf_range_pow
  have mem_ker_lcomp_subtype {P : Submodule R M} {g : M →ₗ[R] D} :
      g ∈ ker (lcomp R D P.subtype) ↔ ∀ x ∈ P, g x = 0 :=
    ⟨fun hg x hx ↦ congr($hg ⟨x, hx⟩), fun hg ↦ LinearMap.ext fun x ↦ hg x x.property⟩
  refine ⟨c, hc, Submodule.codisjoint_iff_exists_add_eq.2 fun g ↦
      ⟨g ∘ₗ K.projection I hKI, g ∘ₗ I.projection K hKI.symm, mem_ker_lcomp_subtype.2 fun x hx ↦
        ?_, mem_ker_lcomp_subtype.2 fun x hx ↦ ?_, LinearMap.ext fun x ↦ ?_⟩,
    fun g hg ↦ ?_, le_antisymm (Submodule.map_le_iff_le_comap.2 fun g hg ↦
      mem_ker_lcomp_subtype.2 fun x hx ↦ ?_) fun g hg ↦ ?_,
    Submodule.disjoint_def.2 fun g hg hg' ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [comp_apply, Submodule.projection_apply_of_mem_right hKI hx, map_zero]
  · rw [comp_apply, Submodule.projection_apply_of_mem_right hKI.symm hx, map_zero]
  · rw [LinearMap.add_apply, comp_apply, comp_apply, ← map_add,
      Submodule.projection_add_projection_eq_self]
  · rw [mem_ker, lcomp_pow, lcomp_apply']
    exact LinearMap.ext fun x ↦ mem_ker_lcomp_subtype.1 hg _ (hI ▸ mem_range_self _ x)
  · exact mem_ker_lcomp_subtype.1 hg _ (T.mapsTo_iSup_ker_pow hx)
  · obtain ⟨h, hhK, hh⟩ := hT.exists_comp_eq D (mem_ker_lcomp_subtype.1 hg)
    exact ⟨h, mem_ker_lcomp_subtype.2 hhK, hh⟩
  · -- `g` vanishes on `K`, and on `I = T(I)` since `g ∘ T = 0`
    obtain ⟨k, i, hk, hi, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hKI.codisjoint x
    obtain ⟨z, -, rfl⟩ := hT.map_iInf_range_pow.ge hi
    rw [map_add, mem_ker_lcomp_subtype.1 hg k hk, zero_add]
    exact congr($hg' z)

/-- **Stability of precomposition.** If `T` is stable, so is precomposition by `T` on the linear
maps `M →ₗ[R] D`, for every module `D`. -/
theorem IsStable.lcomp (hT : T.IsStable) : IsStable (LinearMap.lcomp R D T) := by
  obtain ⟨c, hc, hKI, hK, hI, hd⟩ := hT.lcomp_aux D
  exact isStable_of_codisjoint hc hKI hK hI hd

/-- The stable kernel of precomposition by a stable `T` consists of the maps vanishing on the
stable range of `T`. -/
theorem IsStable.iSup_ker_pow_lcomp (hT : T.IsStable) :
    ⨆ n, ker (LinearMap.lcomp R D T ^ n) =
      ker (LinearMap.lcomp R D (⨅ n, range (T ^ n)).subtype) := by
  obtain ⟨c, -, hKI, hK, hI, hd⟩ := hT.lcomp_aux D
  exact iSup_ker_pow_eq_of_codisjoint hKI hK hI hd

/-- The stable range of precomposition by a stable `T` consists of the maps vanishing on the
stable kernel of `T`. -/
theorem IsStable.iInf_range_pow_lcomp (hT : T.IsStable) :
    ⨅ n, range (LinearMap.lcomp R D T ^ n) =
      ker (LinearMap.lcomp R D (⨆ n, ker (T ^ n)).subtype) := by
  obtain ⟨c, -, hKI, hK, hI, -⟩ := hT.lcomp_aux D
  exact iInf_range_pow_eq_of_codisjoint hKI hK hI

end CommRing

/-! ### The colimit along an endomorphism -/

section IterateColimit

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (T : Module.End R M)

namespace IterateColimit

/-- The transition maps `T ^ (n - m)` of the directed system defining the iterate colimit. -/
def transition (m n : ℕ) (_ : m ≤ n) : Module.End R M :=
  T ^ (n - m)

theorem transition_apply {m n : ℕ} (h : m ≤ n) (x : M) :
    transition T m n h x = (T ^ (n - m)) x := by
  rw [transition]

instance directedSystem : DirectedSystem (fun _ : ℕ ↦ M) (transition T · · ·) where
  map_self i x := by rw [transition_apply, Nat.sub_self, pow_zero, one_apply_eq_self]
  map_map {k j i} hij hjk x := by
    rw [transition_apply, transition_apply, transition_apply, ← mul_apply_eq_comp, ← pow_add]
    congr 2
    omega

end IterateColimit

/-- The *iterate colimit* `M[T⁻¹]` of an endomorphism `T` of `M`: the direct limit of
`M → M → M → ⋯` along `T`, in which `T` becomes invertible. -/
abbrev IterateColimit : Type _ :=
  Module.DirectLimit (fun _ : ℕ ↦ M) (IterateColimit.transition T)

namespace IterateColimit

/-- The map from the `n`-th copy of `M` to the iterate colimit; `mk T n x` is `T⁻ⁿ x`. -/
noncomputable def mk (n : ℕ) : M →ₗ[R] T.IterateColimit :=
  Module.DirectLimit.of R ℕ (fun _ : ℕ ↦ M) (transition T) n

/-- The canonical map from `M` to its iterate colimit along `T`. -/
noncomputable def of : M →ₗ[R] T.IterateColimit :=
  mk T 0

@[simp]
theorem mk_zero : mk T 0 = of T :=
  (rfl)

variable {T}

/-- The class of `Tᵏ x` in the `(n + k)`-th copy of `M` is the class of `x` in the `n`-th. -/
@[simp]
theorem mk_add_pow_apply (n k : ℕ) (x : M) : mk T (n + k) ((T ^ k) x) = mk T n x := by
  have h := Module.DirectLimit.of_f (R := R) (G := fun _ : ℕ ↦ M) (f := transition T)
    (hij := Nat.le_add_right n k) (x := x)
  rwa [transition_apply, Nat.add_sub_cancel_left] at h

/-- Every element of the iterate colimit is `mk T n x` for some stage `n` and `x : M`. -/
theorem exists_eq_mk (z : T.IterateColimit) : ∃ (n : ℕ) (x : M), z = mk T n x := by
  obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
  exact ⟨n, x, rfl⟩

/-- An element of a stage vanishes in the iterate colimit exactly when some power of `T` kills
it. -/
theorem mk_eq_zero_iff {n : ℕ} {x : M} : mk T n x = 0 ↔ ∃ k : ℕ, (T ^ k) x = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [← mk_add_pow_apply n k x, hk, map_zero]⟩
  obtain ⟨j, _, hx⟩ := Module.DirectLimit.of.zero_exact h
  exact ⟨j - n, hx⟩

/-- The kernel of the canonical map to the iterate colimit is the stable kernel of `T`. -/
theorem ker_of : ker (of T) = ⨆ k, ker (T ^ k) := by
  ext x
  rw [mem_ker, ← mk_zero, mk_eq_zero_iff,
    Submodule.mem_iSup_of_directed (fun k ↦ ker (T ^ k)) T.iterateKer.monotone.directed_le]
  simp only [mem_ker]

end IterateColimit

end IterateColimit

section IterateColimit

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {T : Module.End R M}

/-- **The invertible part of a stable endomorphism is its colimit.** For stable `T`, the
canonical map `M → M[T⁻¹]` restricts to a bijection on the stable range of `T`. -/
theorem IsStable.bijective_iterateColimitOf_comp_subtype (h : T.IsStable) :
    Function.Bijective (IterateColimit.of T ∘ₗ (⨅ n, range (T ^ n)).subtype) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun z ↦ ?_⟩
  · refine Submodule.disjoint_def.1 h.isCompl_iSup_ker_pow_iInf_range_pow.symm.disjoint _
      x.property ?_
    rw [← IterateColimit.ker_of]
    exact hx
  · obtain ⟨n, m, rfl⟩ := IterateColimit.exists_eq_mk z
    obtain ⟨c, -, -, hI⟩ := h.exists_ker_pow_eq_iSup_and_range_pow_eq_iInf
    obtain ⟨y, hy, hym⟩ := (map_pow_eq_self h.map_iInf_range_pow (n + c)).ge
      (hI ▸ mem_range_self (T ^ c) m)
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [comp_apply, Submodule.subtype_apply, ← IterateColimit.mk_zero,
      ← IterateColimit.mk_add_pow_apply 0 (n + c) y, zero_add, hym,
      IterateColimit.mk_add_pow_apply]

/-- For stable `T`, the stable range of `T` is identified with the iterate colimit `M[T⁻¹]`
through the canonical map. -/
noncomputable def IsStable.iterateColimitEquiv (h : T.IsStable) :
    (⨅ n, range (T ^ n) : Submodule R M) ≃ₗ[R] T.IterateColimit :=
  LinearEquiv.ofBijective _ h.bijective_iterateColimitOf_comp_subtype

@[simp]
theorem IsStable.iterateColimitEquiv_apply (h : T.IsStable)
    (x : (⨅ n, range (T ^ n) : Submodule R M)) :
    h.iterateColimitEquiv x = IterateColimit.of T x := by
  rw [IsStable.iterateColimitEquiv, LinearEquiv.ofBijective_apply, comp_apply,
    Submodule.subtype_apply]

end IterateColimit

end Module.End
