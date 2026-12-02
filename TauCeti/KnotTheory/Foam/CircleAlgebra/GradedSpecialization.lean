/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Grading
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Specialization
public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars

/-!
# Graded specialization of circle algebras

A graded coefficient map from the equivariant polynomial ring gives the specialized
Chern presentation a total-degree grading. The scalar-extension equivalence is an
isomorphism of graded modules. In particular, the two Chern families and the rectangular
Schur classes retain their quantum degrees after specialization, without flatness or
characteristic assumptions. The degree pieces are submodules over the original ground
ring, rather than over the whole specialized coefficient ring.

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

/-- The Chern-presentation equivalence `baseChangeEquiv`, as an `S`-linear equivalence. -/
def baseChangeSLinearEquiv : S ⊗[MvPolynomial (Fin N) R] CircleAlgebra R N a ≃ₗ[S]
    Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) where
  __ := (baseChangeEquiv (R := R) (S := S) (N := N) (a := a)).toEquiv
  map_add' := map_add baseChangeEquiv
  map_smul' := map_smul baseChangeEquiv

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

end Specialization
end TauCeti.CircleAlgebra
