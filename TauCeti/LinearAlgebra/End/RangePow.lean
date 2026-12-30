/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.End.Basic

/-!
# Stabilising ranges of iterates

Once the decreasing chain `range f ⊇ range f² ⊇ ⋯` of an endomorphism `f` stops at stage `n`, the
kernel and the range of `f ^ n` together span the module. This is the case `g = f ^ n` of the
fact that the kernel and the range of any endomorphism `g` with `range (g ^ 2) = range g` together
span the module. Unlike Mathlib's `LinearMap.eventually_codisjoint_ker_pow_range_pow`, no Artinian
hypothesis is needed: it only serves to make the chain stop. If the kernel chain has also
stopped, the endomorphism restricts to a bijection on the stable range, giving the invertible
part of the Fitting splitting without finite-length assumptions.
If the stable kernel is finite dimensional and complementary to the stable range, then
`LinearMap.finrank_quotient_range_eq_finrank_ker_of_isCompl_pow` identifies the kernel and
cokernel dimensions without requiring the whole space to be finite dimensional.

For linear maps `i : N →ₗ[R] M` and `q : M →ₗ[R] N`, surjectivity of `q.comp i` makes the kernel
and range of `i.comp q` codisjoint (`LinearMap.codisjoint_ker_range_comp_of_surjective`), and
bijectivity makes them complementary (`LinearMap.isCompl_ker_range_comp_of_bijective`).

For an endomorphism `T` and a submodule `I` that `T` maps onto itself, every power of `T` maps `I`
onto itself (`Module.End.map_pow_eq_self`), and if `T` is moreover injective on `I` then so is
every power (`Module.End.disjoint_ker_pow`); `T` is then a bijection of `I`
(`Module.End.bijOn_iff_map_eq_and_disjoint`). Given in addition a submodule `K` with `M = K + I`
that `T ^ c` kills, `I` is the range and `K` is the kernel of `T ^ c`
(`Module.End.range_pow_eq_of_codisjoint`, `Module.End.ker_pow_eq_of_codisjoint`).

Let a linear map intertwine an endomorphism `T` with an injective endomorphism `S`. If the ranges of
the powers of `T` stop, then the map is surjective as soon as some power of `S` carries any given
element into its range (`Module.End.surjective_of_forall_exists_pow_apply_mem_range`).
-/

public section

namespace LinearMap

variable {R M : Type*}

section AddCommMonoid

variable [Semiring R] [AddCommMonoid M] [Module R M] {f : Module.End R M} {n : ℕ}

/-- An endomorphism preserves the kernel of each of its powers. -/
theorem mapsTo_ker_pow (f : Module.End R M) (n : ℕ) :
    Set.MapsTo f (ker (f ^ n)) (ker (f ^ n)) := fun _ ↦
  SemiconjBy.apply_eq_zero (Commute.self_pow f n)

/-- An endomorphism preserves the range of each of its powers. -/
theorem mapsTo_range_pow (f : Module.End R M) (n : ℕ) :
    Set.MapsTo f (range (f ^ n)) (range (f ^ n)) := by
  rintro x ⟨y, rfl⟩
  exact ⟨f y, ((Commute.self_pow f n).apply_apply y).symm⟩

/-- Restricting an endomorphism to the kernel of its `n`th power gives an endomorphism
annihilated by the same power. -/
theorem pow_restrict_ker_pow_eq_zero (f : Module.End R M) (n : ℕ)
    (h : ∀ x ∈ ker (f ^ n), f x ∈ ker (f ^ n) := f.mapsTo_ker_pow n) :
    (f.restrict h : Module.End R (ker (f ^ n))) ^ n = 0 := by
  rw [Module.End.pow_restrict n h]
  ext x
  exact mem_ker.mp x.property

/-- If the range of `f ^ (n + 1)` equals that of `f ^ n`, the ranges of all higher powers of `f`
equal it too. -/
theorem range_pow_add_eq_of_range_pow_succ_eq (h : range (f ^ (n + 1)) = range (f ^ n)) (m : ℕ) :
    range (f ^ (n + m)) = range (f ^ n) := by
  have hrec : ∀ k, range (f ^ (k + 1)) = (range (f ^ k)).map f := fun k => by
    rw [pow_succ', Module.End.mul_eq_comp, range_comp]
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, hrec, ih, ← hrec, h]

end AddCommMonoid

section AddCommGroup

variable {N : Type*} [Semiring R] [AddCommGroup M] [Module R M] {f : Module.End R M} {n : ℕ}

/-- If the range of `f ^ 2` equals that of `f`, the kernel and the range of `f` together span the
module. -/
theorem codisjoint_ker_range_of_range_sq_eq (h : range (f ^ 2) = range f) :
    Codisjoint (ker f) (range f) := by
  refine Submodule.codisjoint_iff_exists_add_eq.mpr fun x => ?_
  obtain ⟨z, hz⟩ : f x ∈ range (f ^ 2) := h ▸ mem_range_self f x
  rw [sq, mul_apply_eq_comp] at hz
  exact ⟨x - f z, f z, by simp [hz], mem_range_self f z, sub_add_cancel x _⟩

/-- Surjectivity of `q.comp i` makes the kernel and range of `i.comp q` codisjoint. -/
theorem codisjoint_ker_range_comp_of_surjective [AddCommMonoid N] [Module R N]
    (i : N →ₗ[R] M) (q : M →ₗ[R] N) (h : Function.Surjective (q.comp i)) :
    Codisjoint (ker (i.comp q)) (range (i.comp q)) := by
  apply codisjoint_ker_range_of_range_sq_eq
  have hcomp : Function.Surjective (q ∘ i) := by simpa only [coe_comp] using h
  have hq : range q = ⊤ := range_eq_top_of_surjective q hcomp.of_comp
  rw [sq, Module.End.mul_eq_comp, ← comp_assoc q i (i.comp q), comp_assoc i q i]
  simp only [range_comp_of_range_eq_top _ hq,
    range_comp_of_range_eq_top _ (range_eq_top_of_surjective _ h)]

/-- Bijectivity of `q.comp i` makes the kernel and range of `i.comp q` complementary. -/
theorem isCompl_ker_range_comp_of_bijective [AddCommMonoid N] [Module R N]
    (i : N →ₗ[R] M) (q : M →ₗ[R] N) (h : Function.Bijective (q.comp i)) :
    IsCompl (ker (i.comp q)) (range (i.comp q)) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, i.codisjoint_ker_range_comp_of_surjective q h.surjective⟩
  rintro x hx ⟨y, rfl⟩
  have hinj : Function.Injective (q ∘ i) := by simpa only [coe_comp] using h.injective
  have hz : (q.comp i) (q y) = (q.comp i) 0 :=
    hinj.of_comp (by simpa only [comp_apply, map_zero] using mem_ker.mp hx)
  rw [comp_apply, h.injective hz, map_zero]

/-- If the range of `f ^ (n + 1)` equals that of `f ^ n`, the kernel and the range of `f ^ n`
together span the module. -/
theorem codisjoint_ker_pow_range_pow_of_range_pow_succ_eq
    (h : range (f ^ (n + 1)) = range (f ^ n)) :
    Codisjoint (ker (f ^ n)) (range (f ^ n)) :=
  codisjoint_ker_range_of_range_sq_eq <| by
    rw [← pow_mul, mul_two, range_pow_add_eq_of_range_pow_succ_eq h]

end AddCommGroup

section Ring

variable [Ring R] [AddCommGroup M] [Module R M]

/-- If both the kernel and range chains stop at `n`, the endomorphism restricts to a
bijection on the stable range. This is the invertible part of the Fitting decomposition;
no finite-length hypothesis is required once stabilization is known. -/
theorem bijective_restrict_range_pow_of_stable (f : Module.End R M) (n : ℕ)
    (hk : ker (f ^ (n + 1)) = ker (f ^ n))
    (hr : range (f ^ (n + 1)) = range (f ^ n))
    (h : ∀ x ∈ range (f ^ n), f x ∈ range (f ^ n) := f.mapsTo_range_pow n) :
    Function.Bijective (f.restrict h : range (f ^ n) →ₗ[R] range (f ^ n)) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y, hy⟩ := x.property
    have hfy : (f ^ (n + 1)) y = 0 := by
      simpa only [pow_succ', mul_apply_eq_comp, hy,
        LinearMap.coe_restrict_apply, ZeroMemClass.coe_zero] using
        congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hy0 := LinearMap.mem_ker.mp (hk ▸ LinearMap.mem_ker.mpr hfy)
    exact Subtype.ext (hy ▸ hy0)
  · intro x
    have hx : (x : M) ∈ range (f ^ (n + 1)) := by
      rw [hr]
      exact x.property
    obtain ⟨y, hy⟩ := hx
    refine ⟨⟨(f ^ n) y, mem_range_self _ _⟩, Subtype.ext ?_⟩
    simpa only [LinearMap.restrict_apply, pow_succ', mul_apply_eq_comp] using hy

end Ring

/-- If the kernel and range chains of an endomorphism stop at `n` with complementary values
and the kernel of `f ^ n` is finite dimensional, then the kernel and cokernel of `f` have equal
dimensions. The ambient space need not be finite dimensional. -/
theorem finrank_quotient_range_eq_finrank_ker_of_isCompl_pow {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) {n : ℕ}
    [FiniteDimensional K (ker (f ^ n))] (hc : IsCompl (ker (f ^ n)) (range (f ^ n)))
    (hk : ker (f ^ (n + 1)) = ker (f ^ n)) (hr : range (f ^ (n + 1)) = range (f ^ n)) :
    Module.finrank K (V ⧸ range f) = Module.finrank K (ker f) := by
  let S := ker (f ^ n)
  have hR : range (f ^ n) ≤ range f := by
    rw [← hr, pow_succ', Module.End.mul_eq_comp]
    exact range_comp_le_range _ _
  have hker : ker f ≤ S := by
    dsimp only [S]
    rw [← hk]
    simpa only [iterateKer_coe, pow_one] using
      f.iterateKer.monotone (Nat.succ_le_succ (Nat.zero_le n))
  have hmaps : ∀ x ∈ S, f x ∈ S := f.mapsTo_ker_pow n
  let g : S →ₗ[K] S := f.restrict hmaps
  let q : S →ₗ[K] V ⧸ range f := (range f).mkQ.domRestrict S
  -- The stable range lies in range f, so every quotient class has a representative in S.
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨x, rfl⟩ := (range f).mkQ_surjective z
    obtain ⟨s, r, hs, hr, hsr⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
    exact ⟨⟨s, hs⟩, (Submodule.Quotient.eq _).mpr
      (by simpa [← hsr] using (range f).neg_mem (hR hr))⟩
  -- Invariance and disjointness identify the kernel of this quotient map with range g.
  have hqker : ker q = range g := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp (mem_ker.mp hx)
      obtain ⟨s, r, hs, hr, hsr⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint y
      have heq : f r = (x : V) - f s := by
        -- The quotient representative x is the underlying vector of the subtype element.
        have hy' : f y = (x : V) := hy
        rw [← hy', ← hsr, map_add]; abel
      have hz : f r = 0 := Submodule.disjoint_def.mp hc.disjoint (f r)
        (by rw [heq]; exact S.sub_mem x.property (f.mapsTo_ker_pow n hs))
        (f.mapsTo_range_pow n hr)
      exact ⟨⟨s, hs⟩, Subtype.ext (sub_eq_zero.mp (heq.symm.trans hz)).symm⟩
    · rintro ⟨y, rfl⟩
      exact mem_ker.mpr (Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨y, rfl⟩)
  -- Rank–nullity for q and g reduces the calculation to their common finite-dimensional domain.
  have hdim := q.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hq, finrank_top, hqker] at hdim
  have hgdim := g.finrank_range_add_finrank_ker
  have hgker : Module.finrank K (ker g) = Module.finrank K (ker f) := by
    dsimp only [g]; rw [ker_restrict]
    exact (Submodule.comapSubtypeEquivOfLe hker).finrank_eq
  omega

end LinearMap

namespace Module.End

open LinearMap

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {T : Module.End R M}
  {K I : Submodule R M} {c : ℕ}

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

/-- Let `f : M →ₗ[R] N` intertwine an endomorphism `T` of `M` with an injective endomorphism `S` of
`N`, and suppose that the decreasing chain of the ranges of the powers of `T` stops. If every
element of `N` is carried into the range of `f` by some power of `S`, then `f` is surjective. -/
theorem surjective_of_forall_exists_pow_apply_mem_range {N : Type*} [AddCommMonoid N] [Module R N]
    {S : Module.End R N} {f : M →ₗ[R] N} (hT : ∃ n, range (T ^ (n + 1)) = range (T ^ n))
    (hf : S ∘ₗ f = f ∘ₗ T) (hS : Function.Injective S)
    (hsurj : ∀ y, ∃ k : ℕ, (S ^ k) y ∈ range f) : Function.Surjective f := by
  intro y
  obtain ⟨n, hn⟩ := hT
  obtain ⟨k, x, hx⟩ := hsurj y
  obtain ⟨z, hz⟩ : (T ^ n) x ∈ range (T ^ (n + k)) :=
    range_pow_add_eq_of_range_pow_succ_eq hn k ▸ mem_range_self _ x
  exact ⟨z, iterate_injective hS (n + k) (by rw [pow_apply_of_comp_eq hf.symm, hz,
    ← pow_apply_of_comp_eq hf.symm, hx, pow_add, mul_apply_eq_comp])⟩

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {T : Module.End R M}
  {I : Submodule R M}

/-- A submodule is mapped bijectively onto itself by `T` exactly when `T` maps it onto itself and
is injective on it. -/
theorem bijOn_iff_map_eq_and_disjoint :
    Set.BijOn T I I ↔ I.map T = I ∧ Disjoint I (ker T) := by
  refine ⟨fun h ↦ ⟨SetLike.coe_injective (by rw [Submodule.map_coe]; exact h.image_eq),
    disjoint_ker_iff_injOn.2 h.injOn⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have := (disjoint_ker_iff_injOn.1 h₂).bijOn_image
  rwa [← Submodule.map_coe, h₁] at this

end Ring

end Module.End

end
