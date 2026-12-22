/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.FormalLifting.Basic

/-!
# Morphisms of presheaves that are not formally smooth

Two standard failures of the infinitesimal lifting property, stated for the native predicate
`TauCeti.FunctorOfPoints.FormallySmooth` on presheaves on the affine site.

* `not_formallySmooth_yoneda_map_aeval_zero`: the origin `h_R ⟶ 𝔸¹_R` (the algebra map
  `R[t] → R`, `t ↦ 0`) is not formally smooth over a nontrivial ring `R`: the `R[ε]`-point
  `t ↦ ε` of `𝔸¹` reduces to the origin modulo `ε`, but does not factor through it.
* `not_formallySmooth_yoneda_map_mu2`: `μ₂ ⟶ Spec 𝔽₂`, with `μ₂` represented by
  `𝔽₂[x] ⧸ (x² - 1)`, is not formally smooth: over `A = 𝔽₂[u] ⧸ (u⁴)` with the square-zero ideal
  `I = (u²)`, the point `1 + u` of `μ₂(A ⧸ I)` has no lift, since every lift squares to `1 + u²`.

Since `aeval 0 : R[X] → R` is surjective, hence an epimorphism,
`formallyUnramified_yoneda_map_of_epi` shows that the origin is formally unramified; by the first
theorem it is not formally étale.
-/

public section

open CategoryTheory Opposite CommAlgCat Polynomial

namespace TauCeti.FunctorOfPoints

section Origin

variable {R : Type*} [CommRing R]

/-- The origin `h_R ⟶ 𝔸¹_R`, given by evaluation `R[t] → R` at `0`, is not formally smooth: the
`R[ε]`-point `t ↦ ε` of the affine line reduces to the origin modulo `ε` but does not lift. -/
theorem not_formallySmooth_yoneda_map_aeval_zero [Nontrivial R] :
    ¬ FormallySmooth (yoneda.map (ofHom (aeval (0 : R) : R[X] →ₐ[R] R)).op) := by
  intro H
  let C := CommAlgCat.of R (DualNumber R)
  let I : Ideal C := TrivSqZeroExt.kerIdeal R R
  have hε : Ideal.Quotient.mk I DualNumber.eps = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, TrivSqZeroExt.mem_kerIdeal_iff_inr, DualNumber.snd_eps]
    -- `DualNumber.eps` is defined as `inr 1`.
    rfl
  obtain ⟨h, hφ, -⟩ := (liftingMap_yoneda_map_surjective_iff _ C I).1
    (H.liftingMap_surjective C I (TrivSqZeroExt.kerIdeal_sq R R))
    (ofHom (aeval (DualNumber.eps : DualNumber R)))
    (ofHom (Algebra.ofId R (C ⧸ I))) (by
      ext
      simp [hε])
  have := congr_arg (fun k ↦ TrivSqZeroExt.snd (k.hom (X : R[X]))) hφ
  simp at this

end Origin

section Mu2

/-- The test algebra `𝔽₂[u] ⧸ (u⁴)`. -/
private noncomputable abbrev TestRing := (ZMod 2)[X] ⧸ Ideal.span {(X ^ 4 : (ZMod 2)[X])}

/-- The generator `u` of `𝔽₂[u] ⧸ (u⁴)`. -/
private noncomputable abbrev u : TestRing := Ideal.Quotient.mk _ X

private lemma u_sq_ne_zero : u ^ 2 ≠ 0 := by
  rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  have := X_pow_dvd_iff.1 h 2 (by norm_num)
  simp at this

private lemma two_eq_zero : (2 : TestRing) = 0 := by
  -- `simp` does not rewrite `algebraMap (ZMod 2) _ 2` to `2`, so go through the natural cast.
  rw [← Nat.cast_ofNat, ← map_natCast (algebraMap (ZMod 2) TestRing), ZMod.natCast_self, map_zero]

private lemma u_pow_four : u ^ 4 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The square-zero ideal `(u²)` of `𝔽₂[u] ⧸ (u⁴)`. -/
private noncomputable abbrev J : Ideal TestRing := Ideal.span {u ^ 2}

private lemma J_sq : J ^ 2 = ⊥ := by
  rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_eq_bot]
  exact u_pow_four

/-- In characteristic `2`, the square of `x + y` with `y ∈ (u²)` is the square of `x`. -/
private lemma sq_add_of_mem {x y : TestRing} (hy : y ∈ J) : (x + y) ^ 2 = x ^ 2 := by
  have hy2 : y ^ 2 = 0 := by
    simpa [J_sq] using Ideal.pow_mem_pow hy 2
  linear_combination (x * y) * two_eq_zero + hy2

/-- `μ₂ ⟶ Spec 𝔽₂` is not formally smooth: with `A = 𝔽₂[u] ⧸ (u⁴)` and `I = (u²)`, the point
`1 + u` of `μ₂(A ⧸ I)` has no lift to `μ₂(A)`, since every lift squares to `1 + u² ≠ 1`. -/
theorem not_formallySmooth_yoneda_map_mu2 :
    ¬ FormallySmooth
      (yoneda.map (ofHom (Algebra.ofId (ZMod 2) (AdjoinRoot (X ^ 2 - 1 : (ZMod 2)[X])))).op) := by
  intro H
  let A := CommAlgCat.of (ZMod 2) TestRing
  have hroot : aeval (Ideal.Quotient.mk J (1 + u)) (X ^ 2 - 1 : (ZMod 2)[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    rw [← map_pow, ← map_one (Ideal.Quotient.mk J), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton'.2 ⟨1, ?_⟩
    linear_combination -u * two_eq_zero
  -- The point `1 + u` of `μ₂(A ⧸ J)`.
  let g := AdjoinRoot.liftAlgHom (X ^ 2 - 1 : (ZMod 2)[X]) (Algebra.ofId (ZMod 2) (TestRing ⧸ J))
    (Ideal.Quotient.mk J (1 + u)) (by simpa [aeval_def, Algebra.ofId_apply] using hroot)
  obtain ⟨h, -, hg⟩ := (liftingMap_yoneda_map_surjective_iff _ A J).1
    (H.liftingMap_surjective A J J_sq) (ofHom (Algebra.ofId _ _)) (ofHom g)
    (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  -- `x` is the lift of `1 + u`; it squares to `1` because it is a root of `x² - 1`.
  set x := h.hom (AdjoinRoot.root (X ^ 2 - 1 : (ZMod 2)[X]))
  have hx : x ^ 2 = 1 := by
    have := (AdjoinRoot.aeval_algHom_eq_zero (X ^ 2 - 1 : (ZMod 2)[X]) h.hom)
    simpa [sub_eq_zero] using this
  have hmem : x - (1 + u) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have := congr_arg (fun k ↦ k.hom (AdjoinRoot.root (X ^ 2 - 1 : (ZMod 2)[X]))) hg
    simpa [quotientMk_apply, g, AdjoinRoot.liftAlgHom_root] using this
  have := sq_add_of_mem (x := 1 + u) hmem
  rw [add_sub_cancel, hx] at this
  apply u_sq_ne_zero
  linear_combination -this - u * two_eq_zero

end Mu2

end TauCeti.FunctorOfPoints
