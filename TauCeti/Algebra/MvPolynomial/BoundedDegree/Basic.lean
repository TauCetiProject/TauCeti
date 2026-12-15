/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Polynomial tests with a degree bound

The submodule `TauCeti.polynomialsDegLEOn c d` consists of polynomial functions
of degree at most `d` in the coordinates `c`. The coordinates need not separate points.
Substitution preserves the bound when every new coordinate has degree at most one
in the old coordinates. A matrix of size `n` with entries of degree at most `d`
has determinant of degree at most `n * d`.
-/

public section

open MvPolynomial

namespace TauCeti

variable {G H I J 𝕜 : Type*} [CommSemiring 𝕜]

/-- The image of formal polynomials of total degree at most `d` under evaluation
at the coordinates `c`. -/
@[expose] noncomputable def polynomialsDegLEOn (c : G → I → 𝕜) (d : ℕ) :
    Submodule 𝕜 (G → 𝕜) :=
  (restrictTotalDegree I 𝕜 d).map ((LinearMap.funLeft 𝕜 𝕜 c).comp (evalₗ 𝕜 I))

/-- Increasing the degree bound enlarges the submodule of polynomial functions. -/
theorem polynomialsDegLEOn_mono (c : G → I → 𝕜) : Monotone (polynomialsDegLEOn c) :=
  fun _ _ h ↦ Submodule.map_mono (restrictTotalDegree_mono I 𝕜 h)

/-- A function represented in the coordinates `c` by a polynomial of degree at most `d`. -/
def BoundedPolynomial (c : G → I → 𝕜) (d : ℕ) (f : G → 𝕜) : Prop :=
  f ∈ polynomialsDegLEOn c d

variable {c : G → I → 𝕜} {d e : ℕ} {f : G → 𝕜}

/-- A polynomial function has a representative of the specified degree bound. -/
theorem boundedPolynomial_iff : BoundedPolynomial c d f ↔
    ∃ p : MvPolynomial I 𝕜, p.totalDegree ≤ d ∧ ∀ g, eval (c g) p = f g := by
  simp only [BoundedPolynomial, polynomialsDegLEOn, Submodule.mem_map, mem_restrictTotalDegree,
    _root_.funext_iff, LinearMap.comp_apply, LinearMap.funLeft_apply, evalₗ_apply]

/-- Evaluation of a polynomial always satisfies its own total degree bound. -/
theorem _root_.MvPolynomial.boundedPolynomial_eval (p : MvPolynomial I 𝕜) (c : G → I → 𝕜) :
    BoundedPolynomial c p.totalDegree (fun g ↦ eval (c g) p) :=
  boundedPolynomial_iff.mpr ⟨p, le_rfl, fun _ ↦ rfl⟩

namespace BoundedPolynomial

theorem const (r : 𝕜) : BoundedPolynomial c 0 (fun _ ↦ r) :=
  boundedPolynomial_iff.mpr ⟨C r, (totalDegree_C _).le, fun _ ↦ eval_C _⟩

theorem coord (i : I) : BoundedPolynomial c 1 (fun g ↦ c g i) :=
  boundedPolynomial_iff.mpr ⟨X i, totalDegree_X_le _, fun _ ↦ eval_X _⟩

theorem mono (hf : BoundedPolynomial c d f) (hle : d ≤ e) : BoundedPolynomial c e f :=
  polynomialsDegLEOn_mono c hle hf

theorem mul {h : G → 𝕜} (hf : BoundedPolynomial c d f) (hh : BoundedPolynomial c e h) :
    BoundedPolynomial c (d + e) (fun g ↦ f g * h g) := by
  obtain ⟨p, hp, he⟩ := boundedPolynomial_iff.mp hf
  obtain ⟨q, hq, he'⟩ := boundedPolynomial_iff.mp hh
  have hm := mul_mem_restrictTotalDegree ((mem_restrictTotalDegree _ _ _).mpr hp)
    ((mem_restrictTotalDegree _ _ _).mpr hq)
  exact boundedPolynomial_iff.mpr ⟨p * q, (mem_restrictTotalDegree _ _ _).mp hm,
    fun g ↦ by rw [map_mul, he, he']⟩

/-- Substitution preserves the degree bound if each pulled-back coordinate
is polynomial of total degree at most one in the source coordinates. -/
theorem comp {b : H → J → 𝕜} (hf : BoundedPolynomial c d f)
    (a : H → G) (ha : ∀ i, BoundedPolynomial b 1 (fun x ↦ c (a x) i)) :
    BoundedPolynomial b d (fun x ↦ f (a x)) := by
  obtain ⟨p, hp, he⟩ := boundedPolynomial_iff.mp hf
  choose q hq hv using fun i ↦ boundedPolynomial_iff.mp (ha i)
  have h := aeval_mem_restrictTotalDegree p (f := q) (fun i _ ↦ hq i)
    ((mem_restrictTotalDegree _ _ _).mpr hp)
  refine boundedPolynomial_iff.mpr ⟨aeval q p, (mem_restrictTotalDegree _ _ _).mp h, ?_⟩
  intro x
  rw [← aeval_eq_eval, comp_aeval_apply]
  simp only [aeval_eq_eval, hv, he]

theorem const_mul (hf : BoundedPolynomial c d f) (r : 𝕜) :
    BoundedPolynomial c d (fun g ↦ r * f g) :=
  (polynomialsDegLEOn c d).smul_mem r hf

theorem mul_const (hf : BoundedPolynomial c d f) (r : 𝕜) :
    BoundedPolynomial c d (fun g ↦ f g * r) := by
  simpa only [mul_comm] using hf.const_mul r

theorem sum {a : J → G → 𝕜} (s : Finset J)
    (h : ∀ i ∈ s, BoundedPolynomial c d (a i)) :
    BoundedPolynomial c d (fun g ↦ ∑ i ∈ s, a i g) := by
  have he : (fun g ↦ ∑ i ∈ s, a i g) = ∑ i ∈ s, a i := by
    ext g
    rw [Finset.sum_apply]
  rw [he]
  exact (polynomialsDegLEOn c d).sum_mem h

/-- If each matrix entry has a representative of degree at most `d`,
the determinant has a representative of degree at most the matrix size times `d`. -/
theorem det {K : Type*} [CommRing K] {c : G → I → K}
    [Fintype J] [DecidableEq J] {A : G → Matrix J J K}
    (h : ∀ i j, BoundedPolynomial c d (fun g ↦ A g i j)) :
    BoundedPolynomial c (Fintype.card J * d) (fun g ↦ (A g).det) := by
  choose p hp he using fun i j ↦ boundedPolynomial_iff.mp (h i j)
  refine boundedPolynomial_iff.mpr ⟨(Matrix.of p).det, totalDegree_det_le hp, ?_⟩
  intro g
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact he i j g

/-- Every submodule of tests of bounded degree in finitely many coordinates
is finitely generated over a Noetherian ring. -/
theorem finite {K : Type*} [CommRing K] [IsNoetherianRing K] [Finite I]
    {c : G → I → K} {V : Submodule K (G → K)}
    (hv : ∀ f ∈ V, BoundedPolynomial c d f) : Module.Finite K V := by
  have hle : V ≤ polynomialsDegLEOn c d := hv
  unfold polynomialsDegLEOn at hle
  exact Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)

end BoundedPolynomial

end TauCeti
