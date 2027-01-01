/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Grading
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Specialization
public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic

/-!
# Graded specialization of circle algebras

A graded coefficient map from the equivariant polynomial ring gives the specialized
Chern presentation a total-degree grading. The scalar-extension equivalence is an
isomorphism of graded modules. In particular, the two Chern families and the rectangular
Schur classes retain their quantum degrees after specialization, without flatness or
characteristic assumptions. The degree pieces are submodules over the original ground
ring, rather than over the whole specialized coefficient ring.

The specialized presentation is moreover a commutative monoid object in the unsigned
symmetric monoidal category of modules over its graded coefficient ring, with unit the
coefficient-algebra map and product the balanced multiplication in the quotient. The
graded comparison preserves both, so it is an isomorphism of commutative monoid objects
between the image of the universal circle algebra under the strong symmetric monoidal
functor `GradedModuleCat.extendScalars` (via Mathlib's `Functor.mapCommMon`) and the
specialized presentation.

The presentation follows H. Wu, *Equivariant colored sl(N)-homology for links*,
arXiv:1002.2662v2, §2.3. The grading uses the balanced tensor over the internally graded
equivariant coefficient ring.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial TensorProduct CategoryTheory

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {N a : ℕ} [Algebra (MvPolynomial (Fin N) R) S]
  [IsScalarTower R (MvPolynomial (Fin N) R) S]
  (𝒮 : ℤ → Submodule R S) [GradedAlgebra 𝒮]
  (hf : ∀ ⦃d : ℤ⦄ ⦃p : MvPolynomial (Fin N) R⦄,
    p ∈ coefficientGrading R N d → algebraMap (MvPolynomial (Fin N) R) S p ∈ 𝒮 d)

namespace Specialization

/-- The Chern-presentation equivalence `baseChangeEquiv`, as an `R`-linear equivalence. -/
def baseChangeLinearEquiv : S ⊗[MvPolynomial (Fin N) R] CircleAlgebra R N a ≃ₗ[R]
    Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) where
  __ := (baseChangeEquiv (R := R) (S := S) (N := N) (a := a)).toEquiv
  map_add' := map_add baseChangeEquiv
  map_smul' r x := by
    -- `baseChangeEquiv` is `S`-linear, and `R` acts through `algebraMap R S` on both sides.
    have h := map_smul baseChangeEquiv (algebraMap R S r) x
    rw [algebraMap_smul, algebraMap_smul] at h
    exact h

/-- The total grading on a specialized Chern presentation along a graded coefficient map. -/
def grading : InternalGrading R
    (Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))) ℤ :=
  (GradedModuleCat.extendScalarsObj hf (CircleAlgebra.gradedModule R N a)).grading.map
    (baseChangeLinearEquiv (R := R) (S := S) (N := N) (a := a))

/-- The specialized degree pieces are the images of the scalar-extension degree pieces. -/
theorem grading_piece (d : ℤ) :
    (grading (a := a) 𝒮 hf).piece d =
      ((GradedModuleCat.extendScalarsObj hf (CircleAlgebra.gradedModule R N a)).grading.piece d).map
        (baseChangeLinearEquiv (R := R) (S := S) (N := N) (a := a)).toLinearMap := by
  rw [grading, InternalGrading.map_piece]

/-- The Chern-presentation equivalence preserves and reflects total degree. -/
@[simp] theorem baseChangeEquiv_mem_grading_iff (d : ℤ)
    (z : S ⊗[MvPolynomial (Fin N) R] CircleAlgebra R N a) :
    baseChangeEquiv z ∈ (grading 𝒮 hf).piece d ↔
      z ∈ (GradedModuleCat.extendScalarsObj hf
        (CircleAlgebra.gradedModule R N a)).grading.piece d := by
  unfold grading
  exact InternalGrading.apply_mem_map_piece_iff _ _ _ _

/-- A specialized degree piece is generated over `R` by products of homogeneous coefficients
and specialized homogeneous circle classes whose degrees add to the given degree. -/
theorem grading_piece_le {d : ℤ}
    {U : Submodule R
      (Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)))}
    (h : ∀ p q : ℤ, p + q = d → ∀ s ∈ 𝒮 p, ∀ z ∈ CircleAlgebra.grading R N a q,
      baseChangeEquiv (s ⊗ₜ z) ∈ U) :
    (grading 𝒮 hf).piece d ≤ U := by
  rw [grading_piece, Submodule.map_le_iff_le_comap]
  apply GradedModuleCat.extendScalarsObj_piece_le_of_add_eq hf _
  intro p q hpq s hs z hz
  exact h p q hpq s hs z (by simpa only [InternalGrading.ofDecomposition_piece] using hz)

instance : SetLike.GradedSMul 𝒮 (grading (a := a) 𝒮 hf).piece where
  smul_mem {p q} s z hs hz := by
    rw [grading_piece, Submodule.mem_map] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨s • x,
      (GradedModuleCat.extendScalarsObj hf (CircleAlgebra.gradedModule R N a)).gradedSMul.smul_mem
        hs hx,
      map_smul (baseChangeEquiv (R := R) (S := S) (N := N) (a := a)) s x⟩

/-- The specialized circle presentation as a module over the graded coefficient ring. -/
abbrev gradedModule : GradedModuleCat 𝒮 where
  carrier := Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))
  grading := grading 𝒮 hf

/-- Graded scalar extension of the universal circle module is its specialized Chern presentation. -/
def gradedBaseChangeIso :
    (GradedModuleCat.extendScalars hf).obj (CircleAlgebra.gradedModule R N a) ≅
      gradedModule (a := a) 𝒮 hf :=
  GradedModuleCat.isoMk (baseChangeSLinearEquiv (R := R) (S := S) (N := N) (a := a))
    (fun d z ↦ (baseChangeEquiv_mem_grading_iff 𝒮 hf d z).symm)

/-- The graded comparison is the existing Chern-presentation equivalence on elements. -/
@[simp] theorem gradedBaseChangeIso_hom_apply
    (z : S ⊗[MvPolynomial (Fin N) R] CircleAlgebra R N a) :
    (gradedBaseChangeIso 𝒮 hf).hom.hom z = baseChangeEquiv z := (rfl)

/-- Its inverse is the inverse Chern-presentation equivalence. -/
@[simp] theorem gradedBaseChangeIso_inv_apply
    (z : Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))) :
    (gradedBaseChangeIso 𝒮 hf).inv.hom z = baseChangeEquiv.symm z := (rfl)

/-- A homogeneous coefficient times a specialized homogeneous class has the sum degree. -/
theorem smul_specialize_mem_grading {p q : ℤ} {s : S} {z : CircleAlgebra R N a}
    (hs : s ∈ 𝒮 p) (hz : z ∈ CircleAlgebra.grading R N a q) :
    s • (RingHom.specializeCircleAlgebra (algebraMap (MvPolynomial (Fin N) R) S) z) ∈
      (grading 𝒮 hf).piece (p + q) := by
  rw [← baseChangeEquiv_one_tmul, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  exact (baseChangeEquiv_mem_grading_iff 𝒮 hf _ _).mpr
    (GradedModuleCat.tmul_mem_extendScalarsObj_piece hf _ hs (by
      simpa only [InternalGrading.ofDecomposition_piece] using hz))

/-- Specializing a homogeneous class preserves its degree. -/
theorem specialize_mem_grading {d : ℤ} {z : CircleAlgebra R N a}
    (hz : z ∈ CircleAlgebra.grading R N a d) :
    RingHom.specializeCircleAlgebra (algebraMap (MvPolynomial (Fin N) R) S) z ∈
      (grading 𝒮 hf).piece d := by
  simpa using smul_specialize_mem_grading 𝒮 hf (s := 1) SetLike.GradedOne.one_mem hz

/-- The first Chern classes retain their quantum degrees under graded specialization. -/
theorem c_mem_grading (i : Fin a) :
    c a (fun j : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X j)) i ∈
      (grading 𝒮 hf).piece (2 * (i.val + 1 : ℤ)) := by
  simpa only [RingHom.specializeCircleAlgebra_c] using
    specialize_mem_grading 𝒮 hf (CircleAlgebra.c_mem_grading R N a i)

/-- The complementary Chern classes retain their quantum degrees. -/
theorem b_mem_grading (i : Fin (N - a)) :
    b a (fun j : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X j)) i ∈
      (grading 𝒮 hf).piece (2 * (i.val + 1 : ℤ)) := by
  simpa only [RingHom.specializeCircleAlgebra_b] using
    specialize_mem_grading 𝒮 hf (CircleAlgebra.b_mem_grading R N a i)

/-- The prescribed rectangular Schur classes remain homogeneous after graded specialization. -/
theorem schur_mem_grading (μ : YoungDiagram) (hμ : μ.rowLen 0 ≤ N - a) :
    schur a (fun j : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X j)) μ ∈
      (grading 𝒮 hf).piece (2 * μ.card) := by
  rw [← baseChangeEquiv_tmul_schur]
  apply (baseChangeEquiv_mem_grading_iff 𝒮 hf _ _).mpr
  simpa only [zero_add] using
    GradedModuleCat.tmul_mem_extendScalarsObj_piece hf (CircleAlgebra.gradedModule R N a)
      (p := 0) SetLike.GradedOne.one_mem (by
        simpa only [InternalGrading.ofDecomposition_piece] using
          CircleAlgebra.schur_mem_grading R N a μ hμ)

/-- Multiplication in the specialized Chern quotient adds total degrees. -/
instance : SetLike.GradedMonoid (grading (a := a) 𝒮 hf).piece where
  one_mem := by
    simpa only [map_one] using specialize_mem_grading 𝒮 hf
      (SetLike.GradedOne.one_mem (A := CircleAlgebra.grading R N a))
  mul_mem {p q} x y hx hy := by
    apply grading_piece_le 𝒮 hf (U := ((grading 𝒮 hf).piece (p + q)).comap
      (LinearMap.mulRight R y)) (fun i j hij s hs z hz ↦ ?_) hx
    apply grading_piece_le 𝒮 hf (U := ((grading 𝒮 hf).piece (p + q)).comap
      (LinearMap.mulLeft R (baseChangeEquiv (s ⊗ₜ z))))
      (fun k l hkl t ht w hw ↦ ?_) hy
    simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul]
    apply (baseChangeEquiv_mem_grading_iff 𝒮 hf _ _).mpr
    have hzw : z * w ∈ (CircleAlgebra.gradedModule R N a).grading.piece (j + l) := by
      simpa only [InternalGrading.ofDecomposition_piece] using SetLike.mul_mem_graded hz hw
    convert GradedModuleCat.tmul_mem_extendScalarsObj_piece hf _
      (SetLike.mul_mem_graded hs ht) hzw using 1
    congr 1
    omega

/-- The specialized presentation is a graded algebra, including over rings with zero divisors. -/
instance : GradedAlgebra (grading (a := a) 𝒮 hf).piece :=
  (grading 𝒮 hf).isInternal.gradedAlgebra

section Monoidal

open MonoidalCategory
open scoped MonObj CategoryTheory.Obj

/-- The specialized circle algebra has its canonical graded unit and multiplication. -/
instance instMonObjGradedModule : MonObj (gradedModule (a := a) 𝒮 hf) := by
  exact MonObj.ofIso (M := GradedModuleCat.ofGradedAlgebra 𝒮 (grading 𝒮 hf).piece)
    (GradedModuleCat.isoMk (LinearEquiv.refl S _) fun _ _ ↦ by
      simp only [GradedModuleCat.ofGradedAlgebra, InternalGrading.ofDecomposition_piece,
        LinearEquiv.refl_apply, gradedModule])

/-- The monoid-object unit is the scalar-algebra map into the specialized quotient. -/
@[simp] theorem gradedModule_one_apply (s : S) :
    (η[gradedModule (a := a) 𝒮 hf]).hom s = algebraMap S _ s := by
  simp only [MonObj.ofIso_one, GradedModuleCat.hom_comp,
    GradedModuleCat.isoMk_hom_hom, LinearMap.comp_apply, LinearEquiv.refl_apply,
    LinearEquiv.coe_toLinearMap, GradedModuleCat.ofGradedAlgebra_one]
  exact GradedModuleCat.algebraUnit_apply 𝒮 (grading (a := a) 𝒮 hf).piece s

/-- The monoid-object product is multiplication of specialized circle classes. -/
@[simp] theorem gradedModule_mul_tmul
    (x y : Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))) :
    (μ[gradedModule (a := a) 𝒮 hf]).hom (x ⊗ₜ[S] y) = x * y := by
  simp only [MonObj.ofIso_mul, GradedModuleCat.hom_comp,
    GradedModuleCat.isoMk_hom_hom, GradedModuleCat.isoMk_inv_hom,
    GradedModuleCat.tensorHom_hom, LinearMap.comp_apply,
    LinearEquiv.refl_apply, LinearEquiv.coe_toLinearMap,
    GradedModuleCat.ofGradedAlgebra_mul]
  exact GradedModuleCat.algebraMul_tmul 𝒮 (grading (a := a) 𝒮 hf).piece x y

/-- The specialized circle algebra is commutative for the unsigned symmetry. -/
instance : IsCommMonObj (gradedModule (a := a) 𝒮 hf) where
  mul_comm := GradedModuleCat.tensor_ext fun x y ↦ by
    simp [GradedModuleCat.hom_comp,
      GradedModuleCat.braiding_hom_tmul (gradedModule 𝒮 hf) (gradedModule 𝒮 hf),
      gradedModule_mul_tmul 𝒮 hf, mul_comm]

/-- The graded base-change comparison preserves the canonical unit and balanced product. -/
instance : IsMonHom (gradedBaseChangeIso (a := a) 𝒮 hf).hom where
  one_hom := by
    apply GradedModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    simp only [Functor.obj.η_def, GradedModuleCat.hom_comp, LinearMap.comp_apply,
      GradedModuleCat.extendScalars_ε, GradedModuleCat.extendScalarsUnitIso_inv_apply]
    -- `simp` does not unify these rewrites with the monoid-object structure maps.
    rw [GradedModuleCat.extendScalars_map_tmul hf
        η[CircleAlgebra.gradedModule R N a] s (1 : MvPolynomial (Fin N) R),
      GradedModuleCat.ofGradedAlgebra_one, GradedModuleCat.algebraUnit_apply, map_one,
      gradedBaseChangeIso_hom_apply, gradedModule_one_apply 𝒮 hf]
    have h := map_smul (baseChangeEquiv (R := R) (S := S) (N := N) (a := a)) (show S from s) 1
    rw [map_one] at h
    simpa [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul'] using h
  mul_hom := by
    apply GradedModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul s z =>
      induction y using TensorProduct.inductionOn with
      | tmul t w =>
        simp only [Functor.obj.μ_def, GradedModuleCat.hom_comp, LinearMap.comp_apply,
          GradedModuleCat.extendScalars_μ, GradedModuleCat.tensorHom_hom,
          GradedModuleCat.extendScalarsTensorIso_inv_tmul hf _ _ s t z w]
        -- As above, these rewrites are instantiated explicitly.
        rw [GradedModuleCat.extendScalars_map_tmul hf
            μ[CircleAlgebra.gradedModule R N a] (s * t) (z ⊗ₜ[MvPolynomial (Fin N) R] w),
          GradedModuleCat.ofGradedAlgebra_mul, GradedModuleCat.algebraMul_tmul,
          TensorProduct.map_tmul, gradedModule_mul_tmul 𝒮 hf]
        -- The Chern-presentation equivalence already preserves algebra multiplication.
        simp only [gradedBaseChangeIso_hom_apply 𝒮 hf, ← map_mul,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add y y' hy hy' => simp_all [tmul_add]
    | add x x' hx hx' => simp_all [add_tmul]

/-- Graded scalar extension of the equivariant circle algebra is its specialized
Chern presentation as a commutative monoid object. -/
def monoidalBaseChangeIso :
    (GradedModuleCat.extendScalars hf).mapCommMon.obj
        (CommMon.mk (CircleAlgebra.gradedModule R N a)) ≅
      CommMon.mk (gradedModule (a := a) 𝒮 hf) :=
  CommMon.mkIso' (gradedBaseChangeIso 𝒮 hf)

/-- Forgetting the commutative monoid structure recovers the graded module comparison. -/
@[simp] theorem monoidalBaseChangeIso_hom_hom_hom :
    (monoidalBaseChangeIso (a := a) 𝒮 hf).hom.hom.hom = (gradedBaseChangeIso 𝒮 hf).hom := (rfl)

/-- The inverse comparison also has the existing graded base-change map as its underlying map. -/
@[simp] theorem monoidalBaseChangeIso_inv_hom_hom :
    (monoidalBaseChangeIso (a := a) 𝒮 hf).inv.hom.hom = (gradedBaseChangeIso 𝒮 hf).inv := (rfl)

end Monoidal


end Specialization
end TauCeti.CircleAlgebra
