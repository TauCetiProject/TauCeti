/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Fiber.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Real
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.Real.Sqrt
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison

/-!
# Examples: numerical intersection numbers of real classes

Let `X = C ×_k C'` be a projective surface with fibre classes `a = [{P} × C']` and
`b = [C × {P'}]` over rational points, for instance the two rulings of `ℙ¹ ×_k ℙ¹`. Then
`(a²) = (b²) = 0` and `(a · b) = 1`, so the real class `√2 a + b` has self-intersection `2√2` and
`a + b` has self-intersection `2`, although no diagonal term contributes. The formal combination
`[a] + [b] - [a ⊗ b]`, which represents `0`, has self-intersection `0`.

On `ℙ¹` the real class `-𝒪(1)` has degree `-1`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry LineBundleClass

universe u

variable (k : Type u) [Field k]

/-! ### Two isotropic classes meeting once -/

section Surface

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The self-intersection of `s [a] + t [b]` is `s² (a²) + 2 s t (a · b) + t² (b²)`. -/
theorem formalEulerIntersectionForm_single_add_single (a b : LineBundleClass X) (s t : ℝ) :
    formalEulerIntersectionForm k (fun _ : Fin 2 ↦ .single a s + .single b t) =
      s ^ 2 * eulerIntersectionNumber k ![a, a] + 2 * s * t * eulerIntersectionNumber k ![a, b] +
        t ^ 2 * eulerIntersectionNumber k ![b, b] := by
  have hba : eulerIntersectionNumber k ![b, a] = eulerIntersectionNumber k ![a, b] := by
    rw [← eulerIntersectionNumber_comp_equiv k ![a, b] (Equiv.swap 0 1)]
    congr 1
    ext i
    fin_cases i <;> simp
  have h (c d : LineBundleClass X) (p q : ℝ) :
      formalEulerIntersectionForm k ![.single c p, .single d q] =
        p * q * eulerIntersectionNumber k ![c, d] := by
    have hcd : ![Finsupp.single c p, Finsupp.single d q] =
        fun i ↦ Finsupp.single (![c, d] i) (![p, q] i) := by
      ext i : 1
      fin_cases i <;> rfl
    rw [hcd, formalEulerIntersectionForm_single]
    simp
  have h₀ (x y z : LineBundleClass X →₀ ℝ) : formalEulerIntersectionForm k ![x + y, z] =
      formalEulerIntersectionForm k ![x, z] + formalEulerIntersectionForm k ![y, z] :=
    (formalEulerIntersectionForm k).cons_add ![z] x y
  have h₁ (x y z : LineBundleClass X →₀ ℝ) : formalEulerIntersectionForm k ![z, x + y] =
      formalEulerIntersectionForm k ![z, x] + formalEulerIntersectionForm k ![z, y] := by
    have hu (w : LineBundleClass X →₀ ℝ) : Function.update ![z, x] 1 w = ![z, w] := by
      ext i : 1
      fin_cases i <;> rfl
    rw [← hu (x + y), MultilinearMap.map_update_add, hu, hu]
  have hc : (fun _ : Fin 2 ↦ Finsupp.single a s + .single b t) =
      ![.single a s + .single b t, .single a s + .single b t] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc, h₀, h₁, h₁, h, h, h, h, hba]
  ring

variable {a b : LineBundleClass X} (haa : eulerIntersectionNumber k ![a, a] = 0)
  (hbb : eulerIntersectionNumber k ![b, b] = 0) (hab : eulerIntersectionNumber k ![a, b] = 1)

include haa hbb hab

/-- `((√2 a + b)²) = 2 √2`. -/
theorem formalEulerIntersectionForm_sqrt_two :
    formalEulerIntersectionForm k (fun _ : Fin 2 ↦ .single a √2 + .single b 1) = 2 * √2 := by
  simp [formalEulerIntersectionForm_single_add_single, haa, hbb, hab]

/-- `((a + b)²) = 2`, from the two terms off the diagonal. -/
theorem formalEulerIntersectionForm_one_one :
    formalEulerIntersectionForm k (fun _ : Fin 2 ↦ .single a 1 + .single b 1) = 2 := by
  simp [formalEulerIntersectionForm_single_add_single, haa, hbb, hab]

omit haa hbb hab in
/-- The formal relation `[a] + [b] - [a ⊗ b]` has self-intersection zero on a proper scheme of
dimension at most two, whatever the numbers of `a` and `b` are. -/
example [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ Fintype.card (Fin 2)) :
    formalEulerIntersectionForm k
      (fun _ : Fin 2 ↦ (.single a 1 + .single b 1 - .single (a * b) 1 : LineBundleClass X →₀ ℝ)) =
        0 := by
  rw [formalEulerIntersectionForm_congr k hX (η := 0) fun _ ↦ by simp [TensorProduct.tmul_add]]
  exact (formalEulerIntersectionForm k).map_zero

/-- The class of `a ⊗ b` is `a + b`, so it has the same self-intersection `2`. -/
example [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ Fintype.card (Fin 2)) :
    formalEulerIntersectionForm k
      (fun _ : Fin 2 ↦ (.single (a * b) 1 : LineBundleClass X →₀ ℝ)) = 2 := by
  rw [formalEulerIntersectionForm_congr k hX (η := fun _ ↦ .single a 1 + .single b 1)
    fun _ ↦ by simp [TensorProduct.tmul_add], formalEulerIntersectionForm_one_one k haa hbb hab]

end Surface

/-! ### Products of curves -/

/-- On a product `C ×_k C'` of curves that is projective of dimension at most two, for instance
`ℙ¹ ×_k ℙ¹`, the fibre classes `a` and `b` over rational points of the two factors have
`((√2 a + b)²) = 2 √2` and `((a + b)²) = 2`. -/
example {X C C' : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    [C.Over (Spec (.of k))] [C'.Over (Spec (.of k))] {f : X ⟶ C} {g : X ⟶ C'}
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 1)]
    (h : IsPullback f g (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))) [g.IsOver (Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 2) (hC : topologicalKrullDim C ≤ 1)
    (hC' : topologicalKrullDim C' ≤ 1)
    {I : C.IdealSheafData} [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))]
    {I' : C'.IdealSheafData} [IsIso (I'.subschemeι ≫ C' ↘ Spec (.of k))]
    (hI : I.IsEffectiveCartier) (hI' : I'.IsEffectiveCartier)
    (hF : (I.comap f).IsEffectiveCartier) (hF' : (I'.comap g).IsEffectiveCartier) :
    let a := (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
    let b := (LineBundleClass.mk hF'.toInvertibleSheaf)⁻¹
    formalEulerIntersectionForm k (fun _ : Fin 2 ↦ .single a √2 + .single b 1) = 2 * √2 ∧
      formalEulerIntersectionForm k (fun _ : Fin 2 ↦ .single a 1 + .single b 1) = 2 := by
  intro a b
  have haa : eulerIntersectionNumber k ![a, a] = 0 := by
    rw [eulerIntersectionNumber_eq_classIntersectionNumber k hX,
      Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_self_eq_zero_of_isPullback k h hI hF
        hC']
  have hbb : eulerIntersectionNumber k ![b, b] = 0 := by
    rw [eulerIntersectionNumber_eq_classIntersectionNumber k hX,
      Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_self_eq_zero_of_isPullback k h.flip hI'
        hF' hC]
  have hab : eulerIntersectionNumber k ![a, b] = 1 := by
    rw [eulerIntersectionNumber_eq_classIntersectionNumber k hX,
      Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_comap_eq_one_of_isPullback k h
        hI' hF hF' hC']
  exact ⟨formalEulerIntersectionForm_sqrt_two k haa hbb hab,
    formalEulerIntersectionForm_one_one k haa hbb hab⟩

/-! ### Scaling, and a negative class on the projective line -/

/-- `((t ω)^r) = t^r (ω^r)` for every real `t`. -/
example {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ} (t : ℝ) (ω : LineBundleClass X →₀ ℝ) :
    formalEulerIntersectionForm k (fun _ : Fin r ↦ t • ω) =
      t ^ r * formalEulerIntersectionForm k fun _ : Fin r ↦ ω := by
  simpa using (formalEulerIntersectionForm k).map_smul_univ (fun _ : Fin r ↦ t) fun _ ↦ ω

/-- The real class `-𝒪(1)` on `ℙ¹` has degree `-1`. -/
example : formalEulerIntersectionForm k
    (fun _ : Fin 1 ↦ .single (projectiveLine.twistingSheafClass k 1) (-1)) = -1 := by
  have := isNoetherian_of_finiteType (projectiveLine k ↘ Spec (.of k))
  have : (projectiveLine k).IsSeparated := .of_isSeparated (projectiveLine k ↘ Spec (.of k))
  rw [formalEulerIntersectionForm_single, eulerIntersectionNumber_eq_eulerDegree k
    (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le,
    projectiveLine.eulerDegree_twistingSheafClass]
  simp
