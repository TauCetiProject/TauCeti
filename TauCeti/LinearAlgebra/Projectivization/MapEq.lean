/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.LinearMap.Proportional

/-!
# Semilinear maps inducing the same projective map

An injective semilinear map over a surjective ring homomorphism, on a source of rank at least two,
is determined up to a nonzero scalar by the map it induces on projective spaces; its ring
homomorphism is determined up to conjugation by that scalar, and exactly over a field. This is the
uniqueness half of the fundamental theorem of projective geometry (Artin, *Geometric Algebra*,
Chapter II, Theorem 2.26).

Let `f : V →ₛₗ[σ] W` and `g : V →ₛₗ[σ'] W` be injective, with `σ` surjective and
`1 < Module.rank K V`, and suppose `Projectivization.map f = Projectivization.map g`. Then `g`
sends every vector to a scalar multiple of its image under `f`, so the linear-algebra results of
`TauCeti.LinearAlgebra.LinearMap.Proportional` apply.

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
