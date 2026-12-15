/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Semilinear maps inducing the same projective map

An injective semilinear map over a surjective ring homomorphism, on a source of rank at least two,
is determined up to a nonzero scalar by the map it induces on projective spaces; its ring
homomorphism is determined up to conjugation by that scalar, and exactly over a field. This is the
uniqueness half of the fundamental theorem of projective geometry (Artin, *Geometric Algebra*,
Chapter II, Theorem 2.26).

Let `f : V →ₛₗ[σ] W` and `g : V →ₛₗ[σ'] W` be injective, with `σ` surjective and
`1 < Module.rank K V`, and suppose `Projectivization.map f = Projectivization.map g`.

* The underlying linear-algebra fact, with no projectivization: if `g` sends every vector to a
  scalar multiple of its image under `f`, then one scalar works for every vector
  (`LinearMap.exists_smul_eq_of_forall_exists_smul`).
* Over division rings there is a nonzero `c` with `g v = c • f v` for every `v`, and `σ'` is `σ`
  conjugated by `c`, that is `σ' a * c = c * σ a`
  (`Projectivization.exists_smul_eq_of_map_eq_map`).
* Over a field, `σ = σ'` (`Projectivization.ringHom_eq_of_map_eq_map`), and two semilinear maps
  over the same `σ` induce the same projective map exactly when they differ by a nonzero scalar
  (`Projectivization.map_eq_map_iff`).

The rank hypothesis cannot be dropped: on the single point of `ℙ ℂ ℂ` the identity and complex
conjugation induce the same map although their automorphisms differ. Surjectivity of `σ` cannot be
dropped either: the inclusion `ℝ →+* ℂ` and the `ℝ`-linear maps `(x, y) ↦ x + i y` and
`(x, y) ↦ x - i y` from `ℝ²` to `ℂ` induce the same constant map to the single point of `ℙ ℂ ℂ`,
and neither is a scalar multiple of the other.
-/

public section

namespace LinearMap

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {σ σ' : K →+* L}

/-- If `g` sends every vector to a scalar multiple of its image under `f`, and `f` keeps the
linearly independent pair `v, w` independent, then a scalar relating `g v` to `f v` also
relates `g w` to `f w`. -/
private theorem apply_eq_smul_of_linearIndependent {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W}
    (hfg : ∀ x, ∃ d : L, g x = d • f x) {v w : V} (hvw : LinearIndependent L ![f v, f w])
    {c : L} (hc : g v = c • f v) : g w = c • f w := by
  obtain ⟨b, hb⟩ := hfg w
  obtain ⟨d, hd⟩ := hfg (v + w)
  have h : c • f v + b • f w = d • f v + d • f w := by
    rw [← hc, ← hb, ← map_add, hd, map_add, smul_add]
  obtain ⟨hcd, hbd⟩ := hvw.eq_of_pair h
  rw [hb, hbd, ← hcd]

/-- Let `f` be injective over a surjective `σ`, on a space of rank at least two, and let `g` send
every vector to a scalar multiple of its image under `f`. Then a scalar relating `g v₀` to `f v₀`
at one nonzero vector `v₀` relates `g v` to `f v` for every `v`. -/
private theorem forall_apply_eq_smul [RingHomSurjective σ] (hV : 1 < Module.rank K V)
    {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W} (hf : Function.Injective f)
    (hfg : ∀ x, ∃ d : L, g x = d • f x) {v₀ : V} (hv₀ : v₀ ≠ 0) {c : L}
    (hc : g v₀ = c • f v₀) (v : V) : g v = c • f v := by
  -- Since `σ` is surjective, `f` keeps linearly independent pairs independent.
  have hfind {v w : V} (hvw : LinearIndependent K ![v, w]) : LinearIndependent L ![f v, f w] := by
    convert hvw.map_of_surjective_injectiveₛ σ f.toAddMonoidHom σ.surjective hf (map_smulₛₗ f)
      using 1
    ext i
    fin_cases i <;> simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- The scalar `c` propagates first to vectors independent of `v₀`, then through such a vector
  -- to the nonzero multiples of `v₀`.
  by_cases hind : LinearIndependent K ![v₀, v]
  · exact apply_eq_smul_of_linearIndependent hfg (hfind hind) hc
  obtain ⟨u, hu⟩ := exists_linearIndependent_pair_of_one_lt_rank hV hv₀
  have hgu := apply_eq_smul_of_linearIndependent hfg (hfind hu) hc
  obtain ⟨a, rfl⟩ : ∃ a : K, a • v₀ = v := by
    by_contra! hne
    exact hind ((LinearIndependent.pair_iff' hv₀).2 hne)
  have ha : a ≠ 0 := by
    rintro rfl
    exact hv (zero_smul K v₀)
  have huv : LinearIndependent K ![u, a • v₀] := by
    simpa using (LinearIndependent.pair_smul_smul_iff isUnit_one ha.isUnit).2
      (LinearIndependent.pair_symm_iff.1 hu)
  exact apply_eq_smul_of_linearIndependent hfg (hfind huv) hgu

/-- Let `f` be injective over a surjective `σ`, on a space of rank at least two, and let `g` send
every vector to a scalar multiple of its image under `f`. Then a single scalar `c` satisfies
`g v = c • f v` for every `v`. -/
theorem exists_smul_eq_of_forall_exists_smul [RingHomSurjective σ] (hV : 1 < Module.rank K V)
    {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W} (hf : Function.Injective f)
    (hfg : ∀ x, ∃ d : L, g x = d • f x) : ∃ c : L, ∀ v, g v = c • f v := by
  have : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hV)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨c, hc⟩ := hfg v₀
  exact ⟨c, forall_apply_eq_smul hV hf hfg hv₀ hc⟩

end LinearMap

namespace Projectivization

section DivisionRing

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {σ σ' : K →+* L}

/-- Two injective semilinear maps `f` and `g` inducing the same map of projective spaces differ by
a nonzero scalar `c`, provided the source has rank at least two and the ring homomorphism `σ` of
`f` is surjective. The ring homomorphisms are then conjugate by `c`. -/
theorem exists_smul_eq_of_map_eq_map [RingHomSurjective σ] (hV : 1 < Module.rank K V)
    {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W} (hf : Function.Injective f) (hg : Function.Injective g)
    (h : map f hf = map g hg) :
    ∃ c : L, c ≠ 0 ∧ (∀ v, g v = c • f v) ∧ ∀ a, σ' a * c = c * σ a := by
  -- Pointwise, `g v` is a multiple of `f v`.
  have hfg : ∀ x, ∃ d : L, g x = d • f x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    obtain ⟨d, hd⟩ := (mk_eq_mk_iff' L _ _ _ _).1 (congrFun h (mk K x hx)).symm
    exact ⟨d, hd.symm⟩
  obtain ⟨c, hc'⟩ := LinearMap.exists_smul_eq_of_forall_exists_smul hV hf hfg
  have : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hV)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hc := hc' v₀
  have hfv₀ : f v₀ ≠ 0 := by
    rw [← map_zero f]
    exact hf.ne hv₀
  refine ⟨c, ?_, hc', fun a ↦ ?_⟩
  · rintro rfl
    rw [zero_smul] at hc
    exact hg.ne hv₀ (hc.trans (map_zero g).symm)
  · apply smul_left_injective L hfv₀
    simp only [mul_smul]
    rw [← hc, ← map_smulₛₗ, hc', map_smulₛₗ]

end DivisionRing

section Field

variable {K L V W : Type*} [DivisionRing K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {σ σ' : K →+* L}
  [RingHomSurjective σ]

/-- Over a field, two injective semilinear maps inducing the same map of projective spaces have the
same ring homomorphism, provided the source has rank at least two and one of the ring
homomorphisms is surjective. -/
theorem ringHom_eq_of_map_eq_map (hV : 1 < Module.rank K V) {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : map f hf = map g hg) :
    σ = σ' := by
  obtain ⟨c, hc, -, hσ⟩ := exists_smul_eq_of_map_eq_map hV hf hg h
  ext a
  exact (mul_right_cancel₀ hc ((hσ a).trans (mul_comm c (σ a)))).symm

/-- Over a field, two injective semilinear maps over the same surjective ring homomorphism induce
the same map of projective spaces exactly when they differ by a nonzero scalar, provided the
source has rank at least two. -/
theorem map_eq_map_iff (hV : 1 < Module.rank K V) {f g : V →ₛₗ[σ] W}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    map f hf = map g hg ↔ ∃ c : L, c ≠ 0 ∧ g = c • f := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hgf, -⟩ := exists_smul_eq_of_map_eq_map hV hf hg h
    exact ⟨c, hc, LinearMap.ext hgf⟩
  · rintro ⟨c, -, rfl⟩
    exact (map_smul_eq_map hf hg).symm

end Field

end Projectivization
