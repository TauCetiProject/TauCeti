/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.GenericFiber

import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

/-!
# The naive local model of a ramified quadratic extension is not flat

Let `a` and `b` be elements of a commutative ring `R`, and let `O = R[T] ⧸ ((T - a)(T - b))`. For
`R` the ring of integers of a `p`-adic field containing both roots of an Eisenstein polynomial of
degree two, `O` is the base change to `R` of the ring of integers of a ramified quadratic extension
of `ℚ_p`. In the basis `1, T - a` of `O`, the module `O²` is `R² × R²`, with `T` acting by
`T (u, v) = (a u, u + b v)`.

The datum `TauCeti.AlgebraicGeometry.ramifiedQuadraticDatum a b` is the EL datum of `O`, the
lattice chain of the multiples of the single lattice `O²`, and the weight space `V_1` of dimension
two on which `T` acts by `a`. Its naive local model classifies the `T`-stable submodules `N` of
`A² × A²` with finite projective quotient `Q` of rank two on which
`det (x + y T | Q) = (x + a y) ^ 2`.

* Where `a - b` is invertible, the determinant condition forces `T = a` on `Q`: by the
  Cayley--Hamilton theorem `(T - a) ^ 2 = 0` on `Q`, and `(T - a)(T - b) = 0`. So `0 × A²` is the
  only point (`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsPoint.eq_ramifiedQuadraticPoint`): the
  generic fibre is a point. This is an instance of the general description of the generic fibre as a
  product of Grassmannians: over an algebra `K` in which `a - b` is invertible the datum is split
  (`TauCeti.AlgebraicGeometry.exists_isSplit_baseChange_ramifiedQuadraticDatum`), and the
  Grassmannians are those of quotients of `K²` of ranks `2` and `0`.
* Where `a = b`, the kernel of `(u, v) ↦ (u 0, v 0)` is a second point
  (`TauCeti.AlgebraicGeometry.isPoint_ramifiedQuadraticPoint'`), on whose quotient `T - a` is
  nilpotent but not zero.

If the model were flat over `R`, with `a - b` a nonzerodivisor, its generic fibre would be
scheme-theoretically dense, so the model would be `Spec R` and would have only one point over
each residue field. So the model is not flat as soon as `a - b` is a nonzerodivisor and not a unit
(`TauCeti.AlgebraicGeometry.not_flat_ramifiedQuadraticDatum`). That naive local
models of ramified data need not be flat was first observed by Pappas.

## Main definitions

* `TauCeti.AlgebraicGeometry.ramifiedQuadraticDatum`: the naive local model datum.
* `TauCeti.AlgebraicGeometry.ramifiedQuadraticPoint` and
  `TauCeti.AlgebraicGeometry.ramifiedQuadraticPoint'`: the submodule `0 × A²` and the kernel of
  `(u, v) ↦ (u 0, v 0)`.

## Main results

* `TauCeti.AlgebraicGeometry.not_flat_ramifiedQuadraticDatum`: its naive local model is not flat.
* `TauCeti.AlgebraicGeometry.exists_isSplit_baseChange_ramifiedQuadraticDatum`: the datum splits
  over an algebra in which `a - b` is invertible.

## References

* G. Pappas, *On the arithmetic moduli schemes of PEL Shimura varieties*, J. Algebraic Geom. 9
  (2000), 577–605, for the failure of flatness in the ramified case.
* G. Pappas, M. Rapoport, *Local models in the ramified case I. The EL-case*, J. Algebraic Geom. 12
  (2003), 107–145, for the naive local models of a totally ramified extension.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian MvPolynomial
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- Multiplication by `T` on `(R[T] ⧸ ((T - a)(T - b)))²` in the basis `1, T - a`: the endomorphism
`(u, v) ↦ (a u, u + b v)` of `R² × R²`. -/
def ramifiedQuadraticEnd (a b : R) : Module.End R ((Fin 2 → R) × (Fin 2 → R)) :=
  (a • LinearMap.fst R _ _).prod (LinearMap.fst R _ _ + b • LinearMap.snd R _ _)

@[simp]
theorem ramifiedQuadraticEnd_apply (a b : R) (x : (Fin 2 → R) × (Fin 2 → R)) :
    ramifiedQuadraticEnd a b x = (a • x.1, x.1 + b • x.2) :=
  (rfl)

/-- `T` is a root of `(X - a)(X - b)`. -/
theorem ramifiedQuadraticEnd_sub_mul_sub (a b : R) :
    (ramifiedQuadraticEnd a b - a • 1) * (ramifiedQuadraticEnd a b - b • 1) = 0 := by
  refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> ext i <;> simp

/-- **The naive local model datum of a ramified quadratic extension**: the single lattice
`(R[T] ⧸ ((T - a)(T - b)))²` with the action of `1` and `T`, quotients of rank `2`, and the
determinant polynomial `(X₀ + a X₁) ^ 2` of the space on which `T` acts by `a`. -/
@[expose]
noncomputable def ramifiedQuadraticDatum (a b : R) :
    NaiveModelDatum R ((Fin 2 → R) × (Fin 2 → R)) 1 (Fin 2) Empty Empty where
  rank := 2
  src := Empty.elim
  tgt := Empty.elim
  trans := Empty.elim
  act _ := ![1, ramifiedQuadraticEnd a b]
  left := Empty.elim
  right := Empty.elim
  form := Empty.elim
  detPoly := (X 0 + C a * X 1) ^ 2

section Points

/-- For `T = a` on `R²`, the determinant polynomial of `1, T` is `(X₀ + a X₁) ^ 2`. -/
private theorem projectiveDetPoly_one_smul_one (a : R) :
    LinearMap.projectiveDetPoly ![1, a • (1 : Module.End R (Fin 2 → R))] =
      (X 0 + C a * X 1) ^ 2 := by
  have h := LinearMap.projectiveDetPoly_smul_one (M := Fin 2 → R)
    (Module.rankAtStalk_fin_fun 2) ![1, a]
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul] at h
  rw [← h]
  congr 1
  ext k : 1
  fin_cases k <;> simp

/-- The endomorphism `(x, y) ↦ (a x, x + b y)` of `R²`. -/
private def lowerEnd (a b : R) : Module.End R (Fin 2 → R) :=
  Matrix.toLin' !![a, 0; 1, b]

private theorem projectiveDetPoly_one_lowerEnd (a b : R) :
    LinearMap.projectiveDetPoly ![1, lowerEnd a b] = (X 0 + C a * X 1) * (X 0 + C b * X 1) := by
  rw [LinearMap.projectiveDetPoly_def, LinearMap.projectiveDet_eq_det, ← LinearMap.det_toMatrix
    (Algebra.TensorProduct.basis (MvPolynomial (Fin 2) R) (Pi.basisFun R (Fin 2)))]
  simp [Matrix.det_fin_two, lowerEnd, mul_comm]

variable (A : Type u) [CommRing A] [Algebra R A]

/-- The kernel of the base change of a surjection `R² × R² → R²`, a point of the Grassmannian. -/
private noncomputable def kerPoint {g : (Fin 2 → R) × (Fin 2 → R) →ₗ[R] (Fin 2 → R)}
    (hg : Function.Surjective g) : G(2, A ⊗[R] ((Fin 2 → R) × (Fin 2 → R)); A) :=
  ofSurjective (g.baseChange A) (LinearMap.baseChange_surjective A hg) fun p ↦
    (Module.rankAtStalk_baseChange p).trans (Module.rankAtStalk_fin_fun 2 _)

private theorem toSubmodule_kerPoint {g : (Fin 2 → R) × (Fin 2 → R) →ₗ[R] (Fin 2 → R)}
    (hg : Function.Surjective g) :
    (kerPoint A hg).toSubmodule = LinearMap.ker (g.baseChange A) :=
  toSubmodule_ofSurjective _ _ _

/-- The kernel of `g` is a point of the naive local model when `T` descends along `g` to an
endomorphism with the prescribed determinant polynomial. -/
private theorem isPoint_kerPoint {a b : R} {g : (Fin 2 → R) × (Fin 2 → R) →ₗ[R] (Fin 2 → R)}
    (hg : Function.Surjective g) {t : Module.End R (Fin 2 → R)}
    (ht : t ∘ₗ g = g ∘ₗ ramifiedQuadraticEnd a b)
    (hP : MvPolynomial.map (algebraMap R A) (LinearMap.projectiveDetPoly ![1, t]) =
      MvPolynomial.map (algebraMap R A) ((X 0 + C a * X 1) ^ 2)) :
    (ramifiedQuadraticDatum a b).IsPoint fun _ ↦ kerPoint A hg := by
  have hψ (k : Fin 2) : (![1, t] k).baseChange A ∘ₗ g.baseChange A =
      g.baseChange A ∘ₗ (![1, ramifiedQuadraticEnd a b] k).baseChange A := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1
    fin_cases k
    · simp [Module.End.one_eq_id]
    · exact ht
  refine ⟨Empty.rec, fun _ k x hx ↦ ?_, Empty.rec, fun _ ↦ ?_⟩
  · rw [toSubmodule_kerPoint, LinearMap.mem_ker] at hx
    have h := LinearMap.congr_fun (hψ k) x
    rw [LinearMap.comp_apply, hx, map_zero] at h
    rw [Submodule.mem_comap, toSubmodule_kerPoint, LinearMap.mem_ker]
    exact h.symm
  · refine (quotientDetPoly_eq_projectiveDetPoly _ _ _ (LinearMap.baseChange_surjective A hg)
      (toSubmodule_kerPoint A hg) hψ).trans ?_
    rw [LinearMap.projectiveDetPoly_baseChange]
    exact hP

/-- The surjection `(u, v) ↦ (u 0, v 0)` of `R² × R²` onto `R²`. -/
def ramifiedQuadraticFirstCoords :
    (Fin 2 → R) × (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.pi ![LinearMap.proj 0 ∘ₗ LinearMap.fst R _ _, LinearMap.proj 0 ∘ₗ LinearMap.snd R _ _]

@[simp]
theorem ramifiedQuadraticFirstCoords_apply (x : (Fin 2 → R) × (Fin 2 → R)) :
    ramifiedQuadraticFirstCoords x = ![x.1 0, x.2 0] := by
  ext i
  fin_cases i <;> rfl

theorem ramifiedQuadraticFirstCoords_surjective :
    Function.Surjective (ramifiedQuadraticFirstCoords (R := R)) := fun x ↦
  ⟨(fun _ ↦ x 0, fun _ ↦ x 1), by ext i; fin_cases i <;> simp⟩

variable (R) in
/-- The submodule `0 × A²` of `A² × A²`, on whose quotient `T` acts by `a`. -/
noncomputable def ramifiedQuadraticPoint : G(2, A ⊗[R] ((Fin 2 → R) × (Fin 2 → R)); A) :=
  kerPoint A LinearMap.fst_surjective

variable (R) in
/-- The kernel of `(u, v) ↦ (u 0, v 0)` on `A² × A²`, on whose quotient `T - a` is not zero. -/
noncomputable def ramifiedQuadraticPoint' : G(2, A ⊗[R] ((Fin 2 → R) × (Fin 2 → R)); A) :=
  kerPoint A ramifiedQuadraticFirstCoords_surjective

@[simp]
theorem toSubmodule_ramifiedQuadraticPoint :
    (ramifiedQuadraticPoint R A).toSubmodule =
      LinearMap.ker ((LinearMap.fst R (Fin 2 → R) (Fin 2 → R)).baseChange A) :=
  toSubmodule_kerPoint A _

@[simp]
theorem toSubmodule_ramifiedQuadraticPoint' :
    (ramifiedQuadraticPoint' R A).toSubmodule =
      LinearMap.ker ((ramifiedQuadraticFirstCoords (R := R)).baseChange A) :=
  toSubmodule_kerPoint A _

/-- `0 × A²` is always a point of the naive local model. -/
theorem isPoint_ramifiedQuadraticPoint (a b : R) :
    (ramifiedQuadraticDatum a b).IsPoint fun _ ↦ ramifiedQuadraticPoint R A :=
  isPoint_kerPoint A (t := a • 1) _ (by ext <;> simp) (by rw [projectiveDetPoly_one_smul_one])

/-- Over an algebra in which `a = b`, the kernel of `(u, v) ↦ (u 0, v 0)` is a point of the naive
local model. -/
theorem isPoint_ramifiedQuadraticPoint' {a b : R} (hab : algebraMap R A a = algebraMap R A b) :
    (ramifiedQuadraticDatum a b).IsPoint fun _ ↦ ramifiedQuadraticPoint' R A := by
  refine isPoint_kerPoint A (t := lowerEnd a b) _ ?_ ?_
  · refine LinearMap.ext fun x ↦ ?_
    ext i
    fin_cases i <;> simp [lowerEnd, mul_comm]
  · simp [projectiveDetPoly_one_lowerEnd, hab, sq]

/-- The two points are different over every nonzero algebra. -/
theorem ramifiedQuadraticPoint_ne [Nontrivial A] :
    ramifiedQuadraticPoint R A ≠ ramifiedQuadraticPoint' R A := by
  intro h
  let x : A ⊗[R] ((Fin 2 → R) × (Fin 2 → R)) := 1 ⊗ₜ (0, Pi.single 0 1)
  have hx : x ∈ (ramifiedQuadraticPoint' R A).toSubmodule := by
    rw [← h, toSubmodule_ramifiedQuadraticPoint]
    simp [x]
  rw [toSubmodule_ramifiedQuadraticPoint', LinearMap.mem_ker] at hx
  have h1 := congrArg (fun y ↦ AlgebraTensorModule.rid R A A
    ((LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1).baseChange A y)) hx
  simp [x] at h1

end Points

section Uniqueness

variable {A : Type u} [CommRing A] [Algebra R A] {a b : R}

/-- **The action on the quotient.** On the quotient by a point of the naive local model over an
algebra in which `a - b` is invertible, `T` acts by `a`. -/
private theorem baseChange_sub_mem (h : IsUnit (algebraMap R A (a - b)))
    {N : Fin 1 → G(2, A ⊗[R] ((Fin 2 → R) × (Fin 2 → R)); A)}
    (hN : (ramifiedQuadraticDatum a b).IsPoint N) (x : A ⊗[R] ((Fin 2 → R) × (Fin 2 → R))) :
    (ramifiedQuadraticEnd a b - a • 1).baseChange A x ∈ (N 0).toSubmodule := by
  let ψ (k : Fin 2) : Module.End A ((A ⊗[R] ((Fin 2 → R) × (Fin 2 → R))) ⧸ (N 0).toSubmodule) :=
    (N 0).toSubmodule.mapQ (N 0).toSubmodule (((ramifiedQuadraticDatum a b).act 0 k).baseChange A)
      ((Module.End.mem_invtSubmodule _).1 (hN.mem_invtSubmodule 0 k))
  have hψ_mk (k : Fin 2) (y : A ⊗[R] ((Fin 2 → R) × (Fin 2 → R))) :
      ψ k (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk ((![1, ramifiedQuadraticEnd a b] k).baseChange A y) :=
    Submodule.mapQ_apply _ _ _ _
  have hψ0 : ψ 0 = 1 := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [hψ_mk]
  have hP : LinearMap.projectiveDetPoly ψ =
      MvPolynomial.map (algebraMap R A) ((X 0 + C a * X 1) ^ 2) :=
    (quotientDetPoly_def _ _ _).symm.trans (hN.quotientDetPoly_eq 0)
  -- the determinant condition gives the characteristic polynomial of `T` on the quotient
  have hrev : LinearMap.projectiveCharpolyRev (ψ 1) =
      (1 - Polynomial.C (algebraMap R A a) * Polynomial.X) ^ 2 := by
    have h1 := LinearMap.aeval_projectiveDetPoly_eq_projectiveCharpolyRev (φ := ψ) (u := ![1, 0])
      (by simp [hψ0]) ![0, 1]
    simpa [hP, sub_eq_add_neg] using h1.symm
  have hCH := LinearMap.aeval_reflect_projectiveCharpolyRev_eq_zero_of_rankAtStalk_le (d := 2)
    (fun p ↦ ((N 0).rankAtStalk_eq p).le) (ψ 1)
  have hsq : (ψ 1 - algebraMap A _ (algebraMap R A a)) ^ 2 = 0 := by
    rw [hrev, Polynomial.reflect_one_sub_C_mul_X_pow] at hCH
    simpa using hCH
  have hsub (c : R) (y : A ⊗[R] ((Fin 2 → R) × (Fin 2 → R))) :
      (ψ 1 - algebraMap A _ (algebraMap R A c)) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk ((ramifiedQuadraticEnd a b - c • 1).baseChange A y) := by
    simp [hψ_mk, LinearMap.baseChange_sub, Module.algebraMap_end_apply]
  -- `(T - a)(T - b) = 0` holds on the whole module, hence on the quotient
  have hmul : (ψ 1 - algebraMap A _ (algebraMap R A a)) *
      (ψ 1 - algebraMap A _ (algebraMap R A b)) = 0 := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mul_apply_eq_comp, hsub, hsub, ← mul_apply_eq_comp, ← LinearMap.baseChange_mul,
      ramifiedQuadraticEnd_sub_mul_sub]
    simp
  -- so `(a - b)(T - a) = 0` on the quotient
  have hzero : algebraMap R A (a - b) • (ψ 1 - algebraMap A _ (algebraMap R A a)) = 0 := by
    rw [Algebra.smul_def, Algebra.commutes, map_sub, map_sub,
      ← sub_sub_sub_cancel_left (algebraMap A _ (algebraMap R A b)) _ (ψ 1),
      mul_sub, hmul, ← sq, hsq, sub_zero]
  rw [← Submodule.Quotient.mk_eq_zero, ← hsub, h.smul_eq_zero.1 hzero, LinearMap.zero_apply]

/-- **Uniqueness.** Over an algebra in which `a - b` is invertible, `0 × A²` is the only point of
the naive local model. -/
theorem NaiveModelDatum.IsPoint.eq_ramifiedQuadraticPoint (h : IsUnit (algebraMap R A (a - b)))
    {N : Fin 1 → G(2, A ⊗[R] ((Fin 2 → R) × (Fin 2 → R)); A)}
    (hN : (ramifiedQuadraticDatum a b).IsPoint N) : N = fun _ ↦ ramifiedQuadraticPoint R A := by
  funext i
  obtain rfl := Subsingleton.elim 0 i
  refine (Module.Grassmannian.eq_of_le fun x hx ↦ ?_).symm
  rw [toSubmodule_ramifiedQuadraticPoint, LinearMap.mem_ker] at hx
  -- `x = (0, v)` is the image of `(v, 0)` under `T - a`
  have key : (ramifiedQuadraticEnd a b - a • 1) ∘ₗ LinearMap.inl R _ _ ∘ₗ LinearMap.snd R _ _ +
      LinearMap.inl R _ _ ∘ₗ LinearMap.fst R (Fin 2 → R) (Fin 2 → R) = LinearMap.id := by
    ext <;> simp
  have hx' := LinearMap.congr_fun (congrArg (LinearMap.baseChange A) key) x
  simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.add_apply,
    LinearMap.comp_apply, hx, map_zero, add_zero, LinearMap.baseChange_id,
    LinearMap.id_apply] at hx'
  rw [← hx']
  exact baseChange_sub_mem h hN _

end Uniqueness

/-- Two `A`-valued points over `R` of the naive local model are equal when `a - b` is invertible in
`A`. -/
private theorem hom_ext_of_isUnit_algebraMap {a b : R} {A : Type u} [CommRing A] [Algebra R A]
    (h : IsUnit (algebraMap R A (a - b)))
    {f g : Spec (.of A) ⟶ (ramifiedQuadraticDatum a b).scheme.left}
    (hf : f ≫ (ramifiedQuadraticDatum a b).scheme.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hg : g ≫ (ramifiedQuadraticDatum a b).scheme.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) : f = g := by
  let f' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ _ := Over.homMk f hf
  let g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ _ := Over.homMk g hg
  have hfg : f' = g' := NaiveModelDatum.homEquiv.injective <| Subtype.ext <|
    ((NaiveModelDatum.homEquiv f').property.eq_ramifiedQuadraticPoint h).trans
      ((NaiveModelDatum.homEquiv g').property.eq_ramifiedQuadraticPoint h).symm
  exact congrArg Over.Hom.left hfg

/-- Two morphisms over `R` from a scheme on which `a - b` is invertible to the naive local model
are equal. -/
private theorem hom_ext_of_isUnit {a b : R} {K : Type u} [CommRing K] [Algebra R K]
    (h : IsUnit (algebraMap R K (a - b))) {T : Scheme.{u}} (p : T ⟶ Spec (.of K))
    {f g : T ⟶ (ramifiedQuadraticDatum a b).scheme.left}
    (hf : f ≫ (ramifiedQuadraticDatum a b).scheme.hom =
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (hg : g ≫ (ramifiedQuadraticDatum a b).scheme.hom =
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))) : f = g := by
  refine Scheme.hom_ext_of_forall_spec_over p fun S _ _ j hj ↦ ?_
  let : Algebra R S := Algebra.compHom S (algebraMap R K)
  have : IsScalarTower R K S := .of_algebraMap_eq' rfl
  have hbase : j ≫ p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [← Category.assoc, hj, Spec.algebraMap_comp_algebraMap]
  have hS : IsUnit (algebraMap R S (a - b)) := by
    rw [IsScalarTower.algebraMap_apply R K S]
    exact h.map _
  exact hom_ext_of_isUnit_algebraMap hS (by rw [Category.assoc, hf, hbase])
    (by rw [Category.assoc, hg, hbase])

/-- **The naive local model of a ramified quadratic extension is not flat.** If `a - b` is a
nonzerodivisor of `R` and not a unit, the naive local model of the datum
`ramifiedQuadraticDatum a b` is not flat over `R`. -/
theorem not_flat_ramifiedQuadraticDatum {a b : R} (h : a - b ∈ nonZeroDivisors R)
    (h' : ¬ IsUnit (a - b)) : ¬ Flat (ramifiedQuadraticDatum a b).scheme.hom := by
  intro hflat
  set D := ramifiedQuadraticDatum a b
  let K := Localization.Away (a - b)
  have hK : Function.Injective (algebraMap R K) :=
    IsLocalization.injective K (Submonoid.powers_le.2 h)
  -- the section of the model defined by the point `0 × R²`
  let σ : Spec (.of R) ⟶ D.scheme.left := (NaiveModelDatum.homEquiv.symm
    ⟨_, isPoint_ramifiedQuadraticPoint R a b⟩).left
  have hσ : σ ≫ D.scheme.hom = 𝟙 _ := (Over.w _).trans <| by
    simp
  -- by flatness the generic fibre is schematically dense, so the model is this section
  have hid : 𝟙 D.scheme.left = D.scheme.hom ≫ σ := by
    refine ext_of_genericFiberι_eq R K hK D.scheme.hom D.scheme.hom
      (by rw [Category.assoc, hσ, Category.id_comp, Category.comp_id]) ?_
    refine hom_ext_of_isUnit (IsLocalization.Away.algebraMap_isUnit (a - b))
      (genericFiber R K D.scheme.hom).hom ?_ ?_
    · rw [Category.comp_id, genericFiberι_toBase]
    · rw [Category.assoc, Category.assoc, hσ, Category.comp_id, genericFiberι_toBase]
  -- but over a residue field in which `a = b` it has two points
  obtain ⟨m, hm, hab⟩ := exists_max_ideal_of_mem_nonunits h'
  let k := R ⧸ m
  have : Nontrivial k := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  have hk : algebraMap R k a = algebraMap R k b := Ideal.Quotient.eq.2 hab
  have hpt (f g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R k))) ⟶ D.scheme) :
      f = g := by
    refine Over.OverMorphism.ext ?_
    rw [← Category.comp_id f.left, ← Category.comp_id g.left, hid, ← Category.assoc,
      ← Category.assoc, Over.w, Over.w]
  have h0 := hpt (NaiveModelDatum.homEquiv.symm ⟨_, isPoint_ramifiedQuadraticPoint k a b⟩)
    (NaiveModelDatum.homEquiv.symm ⟨_, isPoint_ramifiedQuadraticPoint' k hk⟩)
  exact ramifiedQuadraticPoint_ne k
    (congrFun (congrArg Subtype.val (NaiveModelDatum.homEquiv.symm.injective h0)) 0)

section Split

/-- The coordinates on `R² × R²` in which `T` is diagonal, with eigenvalues `a` and `b`, when
`a - b` is the unit `c`: they send `(u, v)` to `u` and `u - c v`. -/
private def ramifiedQuadraticCoords (c : Rˣ) :
    ((Fin 2 → R) × (Fin 2 → R)) ≃ₗ[R] (Fin 2 → Fin 1 → Fin 2 → R) :=
  ((LinearEquiv.refl R _).skewProd (.smulOfUnit (-c)) .id).trans <|
    (LinearEquiv.finTwoArrow R _).symm.trans <|
      .piCongrRight fun _ ↦ (LinearEquiv.funUnique (Fin 1) R _).symm

private theorem ramifiedQuadraticCoords_apply (c : Rˣ) (x : (Fin 2 → R) × (Fin 2 → R)) :
    ramifiedQuadraticCoords c x = ![fun _ ↦ x.1, fun _ ↦ x.1 - (c : R) • x.2] := by
  ext i j k
  fin_cases i <;>
    simp [ramifiedQuadraticCoords, LinearEquiv.smulOfUnit_apply, neg_add_eq_sub]

/-- If `a - b` is a unit, `1` and `T` span the algebra `R × R` of diagonal operators. -/
private theorem span_ramifiedQuadratic {a b : R} (hab : IsUnit (a - b)) :
    Submodule.span R
      (Set.range (![1, ![a • 1, b • 1]] : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) R)) = ⊤ := by
  obtain ⟨c, hc⟩ := hab
  refine eq_top_iff.2 fun y _ ↦ ?_
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair]
  refine ⟨y 0 0 0 - (↑c⁻¹ : R) * (y 0 0 0 - y 1 0 0) * a, (↑c⁻¹ : R) * (y 0 0 0 - y 1 0 0), ?_⟩
  have h : (↑c⁻¹ : R) * (a - b) = 1 := by rw [← hc, Units.inv_mul]
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · simp
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.add_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linear_combination (-(y 0 0 0 - y 1 0 0)) * h

open scoped Matrix.Module in
/-- **The datum splits over an algebra in which `a - b` is invertible**, with `T` acting by `a` and
by `b` on the two summands `K²`, and with quotients of ranks `2` and `0`. By
`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit.isPullback_flagGrassmannianProduct`,
the fibre of the naive local model over `K` is the product of the Grassmannians of quotients of `K²`
of ranks `2` and `0`. -/
theorem exists_isSplit_baseChange_ramifiedQuadraticDatum {a b : R} {K : Type u} [CommRing K]
    [Algebra R K] (hab : IsUnit (algebraMap R K (a - b))) :
    ∃ (e : Fin 1 → (K ⊗[R] ((Fin 2 → R) × (Fin 2 → R))) ≃ₗ[K] (Fin 2 → Fin 1 → Fin 2 → K))
      (ρ : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) K),
      ((ramifiedQuadraticDatum a b).baseChange K).IsSplit e ρ ![2, 0] := by
  rw [map_sub] at hab
  have hspan := span_ramifiedQuadratic hab
  obtain ⟨c, hc⟩ := hab
  let f : (K ⊗[R] ((Fin 2 → R) × (Fin 2 → R))) ≃ₗ[K] ((Fin 2 → K) × (Fin 2 → K)) :=
    (TensorProduct.prodRight R K K _ _).trans
      ((piScalarRight R K K (Fin 2)).prodCongr (piScalarRight R K K (Fin 2)))
  have hf : f.toLinearMap ∘ₗ (ramifiedQuadraticEnd a b).baseChange K =
      ramifiedQuadraticEnd (algebraMap R K a) (algebraMap R K b) ∘ₗ f.toLinearMap := by
    ext <;> simp [f, Algebra.smul_def]
  refine ⟨fun _ ↦ f.trans (ramifiedQuadraticCoords c), _, hspan, fun _ k x ↦ ?_, fun a ↦ a.elim,
    fun i j ↦ ?_, ?_, ?_⟩
  · have hx := LinearMap.congr_fun hf x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    ext i j l
    fin_cases k <;> fin_cases i <;> fin_cases j
    · simp [ramifiedQuadraticDatum]
    · simp [ramifiedQuadraticDatum]
    · simp [ramifiedQuadraticCoords_apply, ramifiedQuadraticDatum, hx]
    · simp only [ramifiedQuadraticDatum, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, LinearEquiv.trans_apply, hx, ramifiedQuadraticEnd_apply,
        ramifiedQuadraticCoords_apply, hc, smul_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply', Matrix.Module.smul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      ring
  · rw [Subsingleton.elim i j]
    exact .refl _
  · simp [ramifiedQuadraticDatum]
  · simp [ramifiedQuadraticDatum, Fin.prod_univ_two, Fin.sum_univ_two, mul_comm, -algebraMap_smul]

end Split

end TauCeti.AlgebraicGeometry
