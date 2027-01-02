/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.Naive.Basic
public import TauCeti.RingTheory.Grassmannian.Modification

/-!
# Kernel chains of points of the naive local model

For a point over `A` and a surjection `B → A`, modify each lattice over `B` by the
corresponding quotient over `A`. This is the kernel construction of Scholze and Weinstein,
*Berkeley Lectures on p-adic Geometry*, Proposition 21.6.9, for the finite determining
segment in `NaiveModelDatum`. In the de Rham application the surjection is Fontaine's
map from the positive de Rham period ring.

The chain remembers the point, including over nonreduced rings. The image criterion uses
the reductions of the lattices in the original ambient module, so the determinant condition
is still the full polynomial identity of `NaiveModelDatum.IsPoint`. The chain respects
transitions and order actions. For perfect pairings and half-rank quotients, the two
modified lattices are dual with values in the invertible kernel ideal.

These are assertions about the modified modules. Local standardness of the resulting chain
as a chain with extra structure is a separate question.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry.NaiveModelDatum

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
  {κ τ β : Type*} [Fintype κ] {D : NaiveModelDatum R M n κ τ β}
  {A : Type u} {B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra B A] [IsScalarTower R B A]
  (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.scheme)

variable (B) in
/-- The family of kernels of the maps from the original lattices over `B` to the
quotients classified by the affine point `g` over `A`. -/
noncomputable def kernelChain (i : Fin n) : Submodule B (B ⊗[R] M) :=
  ((homEquiv g).val i).modification B

/-- Each step is the elementary modification at the corresponding Grassmannian point. -/
theorem kernelChain_apply (i : Fin n) :
    kernelChain B g i = ((homEquiv g).val i).modification B := (rfl)

/-- Membership in a kernel step is tested by reduction to the corresponding point. -/
@[simp]
theorem mem_kernelChain_iff {i : Fin n} {x : B ⊗[R] M} :
    x ∈ kernelChain B g i ↔ (IsScalarTower.toAlgHom R B A).toLinearMap.rTensor M x ∈
      ((homEquiv g).val i).toSubmodule := by
  rw [kernelChain_apply, mem_modification_iff]

/-- Each kernel step contains the original lattice multiplied by the kernel ideal. -/
theorem smul_top_le_kernelChain (i : Fin n) :
    RingHom.ker (algebraMap B A) • (⊤ : Submodule B (B ⊗[R] M)) ≤ kernelChain B g i := by
  rw [kernelChain_apply]
  exact smul_top_le_modification _

/-- The steps are finite if the ambient lattice and the kernel ideal are finite. -/
theorem finite_kernelChain (h : Function.Surjective (algebraMap B A))
    [Module.Finite B (B ⊗[R] M)] [Module.Finite B (RingHom.ker (algebraMap B A))] (i : Fin n) :
    Module.Finite B (kernelChain B g i) := by
  rw [kernelChain_apply]
  exact finite_modification _ h

/-- The steps are projective if the ambient lattice and the kernel ideal are projective. -/
theorem projective_kernelChain (h : Function.Surjective (algebraMap B A))
    [Module.Projective B (B ⊗[R] M)] [Module.Projective B (RingHom.ker (algebraMap B A))]
    (i : Fin n) : Module.Projective B (kernelChain B g i) := by
  rw [kernelChain_apply]
  exact projective_modification _ h

/-- Modification is injective on affine points for every surjective reduction map. -/
theorem kernelChain_injective (h : Function.Surjective (algebraMap B A)) :
    Function.Injective (kernelChain (D := D) (A := A) B) := by
  intro g g' e
  apply homEquiv.injective
  apply Subtype.ext
  funext i
  apply modification_injective h
  rw [← kernelChain_apply, ← kernelChain_apply, e]

variable {B : Type u} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] in
/-- A family of submodules is the kernel chain of a unique point exactly when it contains
the divisor multiples and its reductions are Grassmannian points satisfying the naive
model conditions. -/
theorem existsUnique_kernelChain_eq_iff (h : Function.Surjective (algebraMap B A))
    (L : Fin n → Submodule B (B ⊗[R] M)) :
    (∃! g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.scheme,
      kernelChain B g = L) ↔
      (∀ i, RingHom.ker (algebraMap B A) • ⊤ ≤ L i) ∧
      ∃ N : Fin n → G(D.rank, A ⊗[R] M; A), D.IsPoint N ∧
        ∀ i, (N i).toSubmodule = (baseChangeMkQ A (L i)).ker := by
  constructor
  · rintro ⟨g, rfl, -⟩
    refine ⟨smul_top_le_kernelChain g, (homEquiv g).val, (homEquiv g).property, fun i ↦ ?_⟩
    exact (modification_eq_iff _ h (smul_top_le_kernelChain g i)).mp
      (kernelChain_apply g i).symm
  · rintro ⟨hL, N, hN, he⟩
    let g := homEquiv.symm ⟨N, hN⟩
    have hg : kernelChain B g = L := by
      funext i
      rw [kernelChain_apply, modification_eq_iff _ h (hL i)]
      simpa only [g, Equiv.apply_symm_apply] using he i
    exact ⟨g, hg, fun _ h' ↦ kernelChain_injective h (h'.trans hg.symm)⟩

/-- Transitions, including the period maps, preserve the modified lattices. -/
theorem map_kernelChain_le (a : τ) :
    (kernelChain B g (D.src a)).map ((D.trans a).baseChange B) ≤ kernelChain B g (D.tgt a) := by
  rw [kernelChain_apply, kernelChain_apply]
  exact map_modification_le _ _ _ ((homEquiv g).property.map_trans_le a)

/-- Each modified lattice is stable under the generators of the order. -/
theorem kernelChain_mem_invtSubmodule (i : Fin n) (k : κ) :
    kernelChain B g i ∈ Module.End.invtSubmodule ((D.act i k).baseChange B) := by
  rw [kernelChain_apply, Module.End.mem_invtSubmodule_iff_map_le]
  exact map_modification_le _ _ _ ((Module.End.mem_invtSubmodule_iff_map_le _).mp
    ((homEquiv g).property.mem_invtSubmodule i k))

variable {B : Type u} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] in
/-- In a commutative square with `B → A` surjective, suppose the image of its kernel
generates the kernel of `B' → A'`. Each new kernel step is the `B'`-span of the image
of the corresponding old kernel step. -/
theorem kernelChain_of_comp {A' B' : Type u} [CommRing A'] [CommRing B']
    [Algebra R A'] [Algebra R B'] [Algebra B' A'] [IsScalarTower R B' A']
    (f : A →ₐ[R] A') (φ : B →ₐ[R] B')
    (hsq : (IsScalarTower.toAlgHom R B' A').comp φ = f.comp (IsScalarTower.toAlgHom R B A))
    (h : Function.Surjective (algebraMap B A))
    (hker : RingHom.ker (algebraMap B' A') ≤ (RingHom.ker (algebraMap B A)).map φ)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A'))) ⟶ D.scheme)
    (hg : Spec.map (CommRingCat.ofHom (f : A →+* A')) ≫ g.left = g'.left) (i : Fin n) :
    kernelChain B' g' i = Submodule.span B' (φ.toLinearMap.rTensor M '' kernelChain B g i) := by
  rw [kernelChain_apply, kernelChain_apply, homEquiv_apply_of_comp f g g' hg]
  exact modification_map _ hsq h hker

variable [Module.Invertible B (RingHom.ker (algebraMap B A))]
  [Module.Finite A (A ⊗[R] M)] [Module.Projective A (A ⊗[R] M)] (b : β)
  [((D.form b).baseChangePairing A).IsPerfPair] [((D.form b).baseChangePairing B).IsPerfPair]

/-- **Duality of the modified chain.** If the pairing is perfect over `A` and `B` and
the quotients have half rank, the modification of the first lattice is the dual of the
modification of the second with values in the divisor ideal. -/
noncomputable def kernelChainDuality (h : Function.Surjective (algebraMap B A))
    (hr : ∀ p, Module.rankAtStalk (R := A) (A ⊗[R] M) p = D.rank + D.rank) :
    kernelChain B g (D.left b) ≃ₗ[B]
      (kernelChain B g (D.right b) →ₗ[B] RingHom.ker (algebraMap B A)) :=
  LinearEquiv.ofBijective (modificationPairing B _ _ (D.form b)
    (by
      rw [← LinearMap.BilinForm.baseChange_eq_baseChangePairing]
      exact (homEquiv g).property.form_eq_zero b))
    (bijective_modificationPairing _ _ _ _ h hr).1

variable (h : Function.Surjective (algebraMap B A))
  (hr : ∀ p, Module.rankAtStalk (R := A) (A ⊗[R] M) p = D.rank + D.rank)

/-- The duality uses the original form, with its values read in the ideal. -/
@[simp]
theorem coe_kernelChainDuality_apply (x : kernelChain B g (D.left b))
    (y : kernelChain B g (D.right b)) :
    (kernelChainDuality g b h hr x y : B) = (D.form b).baseChange B x y := by
  rw [LinearMap.BilinForm.baseChange_eq_baseChangePairing]
  -- Each step is the modification by definition, and ofBijective keeps its forward map.
  exact coe_modificationPairing_apply _ _ (D.form b) _ x y

end TauCeti.AlgebraicGeometry.NaiveModelDatum
