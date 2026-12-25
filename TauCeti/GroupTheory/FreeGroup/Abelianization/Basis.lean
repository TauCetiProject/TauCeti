/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Abelianization.Representation
public import TauCeti.GroupTheory.FreeGroup.Rank
import TauCeti.GroupTheory.FreeGroup.Basis

/-!
# The abelianization representation in a free basis

For a finite free basis `b` of `G`, the columns of `b.autToGL γ` are the coordinates of the
images of the basis classes under the automorphism induced by `γ` on the abelianization.
In particular the kernel is independent of the basis, even of its indexing type.

Transporting the surjectivity of `TauCeti.FreeGroup.autToGL` to these coordinates gives
`IsFreeGroup.abelianizationCongr_surjective`: every automorphism of the abelianization of a
finitely generated free group lifts to an automorphism of the group. The representation also
descends to a surjection `FreeGroupBasis.outerAutToGL` on outer automorphisms, with kernel
the image of the original kernel.

## References

* J. Breitner, *Loop subgroups of `F_r` and the image of their stabilizer subgroups in
  `GL_r(ℤ)`*, Israel J. Math. 191 (2012), 545–557, Definition 9 and Proposition 18.
-/

public section

open Matrix TauCeti

namespace FreeGroupBasis

variable {ι G : Type*} [Group G] [DecidableEq ι]

/-- Exponent sums in the word representing `g` in a free basis are the coordinates of its
class in the corresponding basis of the abelianization. -/
theorem expSum_repr (b : FreeGroupBasis ι G) (g : G) :
    (FreeGroup.expSum (b.repr g)).toAdd =
      ⇑(b.abelianizationBasis.repr (.ofMul (Group.Abelianization.of g))) := by
  let e : Additive (Group.Abelianization G) ≃ₗ[ℤ]
      Additive (Group.Abelianization (FreeGroup ι)) :=
    b.repr.abelianizationCongr.toAdditive.toIntLinearEquiv
  have he : b.abelianizationBasis.repr = e.trans (ofFreeGroup ι).abelianizationBasis.repr := by
    refine Module.Basis.repr_eq_iff'.mpr fun i => ?_
    rw [LinearEquiv.trans_apply, ← Module.Basis.apply_eq_iff]
    simp [e]
  rw [FreeGroup.expSum_eq_repr, he]
  simp [e]

variable [Fintype ι]

/-- The matrix of the induced automorphism in the basis of generator classes is `b.autToGL γ`. -/
theorem toMatrix_abelianizationCongr (b : FreeGroupBasis ι G) (γ : MulAut G) :
    LinearMap.toMatrix b.abelianizationBasis b.abelianizationBasis
        γ.abelianizationCongr.toAdditive.toIntLinearEquiv.toLinearMap =
      (b.autToGL γ : Matrix ι ι ℤ) := by
  ext i j
  rw [LinearMap.toMatrix_apply, autToGL_apply, expSum_repr, abelianizationBasis_apply]
  simp

/-- An automorphism of `G` induces `φ` on the abelianization exactly when its exponent-sum
matrix is the matrix of `φ` in the basis of generator classes. -/
theorem abelianizationCongr_eq_iff (b : FreeGroupBasis ι G) (γ : MulAut G)
    (φ : MulAut (Group.Abelianization G)) :
    γ.abelianizationCongr = φ ↔
      (b.autToGL γ : Matrix ι ι ℤ) = LinearMap.toMatrix b.abelianizationBasis
        b.abelianizationBasis φ.toAdditive.toIntLinearEquiv.toLinearMap := by
  rw [← toMatrix_abelianizationCongr, (LinearMap.toMatrix _ _).injective.eq_iff]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  apply MulEquiv.toAdditive.injective
  exact AddEquiv.ext fun x => by simpa using LinearMap.congr_fun h x

/-- Every invertible integral matrix occurs in any given finite free basis. -/
theorem autToGL_surjective (b : FreeGroupBasis ι G) : Function.Surjective b.autToGL := by
  rw [autToGL_def, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact TauCeti.FreeGroup.autToGL_surjective.comp (MulAut.congr b.repr).surjective

/-- The kernel consists of the automorphisms acting trivially on the abelianization. -/
theorem mem_ker_autToGL_iff (b : FreeGroupBasis ι G) {γ : MulAut G} :
    γ ∈ b.autToGL.ker ↔ γ.abelianizationCongr = MulEquiv.refl (Group.Abelianization G) := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, b.abelianizationCongr_eq_iff]
  have h : (MulEquiv.refl (Group.Abelianization G)).toAdditive.toIntLinearEquiv.toLinearMap =
      LinearMap.id := by ext; simp
  rw [h, LinearMap.toMatrix_id]

/-- The kernel of the abelianization representation is independent of the free basis. -/
theorem ker_autToGL_eq {κ : Type*} [DecidableEq κ] [Fintype κ]
    (b : FreeGroupBasis ι G) (c : FreeGroupBasis κ G) : b.autToGL.ker = c.autToGL.ker := by
  ext γ
  rw [mem_ker_autToGL_iff, mem_ker_autToGL_iff]

/-- The representation of the outer automorphism group on the abelianization in the basis
of classes of `b`. -/
def outerAutToGL (b : FreeGroupBasis ι G) : OuterAut G →* GL ι ℤ :=
  TauCeti.FreeGroup.outerAutToGL.comp (OuterAut.congr b.repr).toMonoidHom

/-- Transport the standard outer representation along the isomorphism induced by `b.repr`. -/
theorem outerAutToGL_def (b : FreeGroupBasis ι G) :
    b.outerAutToGL = TauCeti.FreeGroup.outerAutToGL.comp (OuterAut.congr b.repr).toMonoidHom :=
  (rfl)

/-- On the outer class of `γ`, the representation gives the matrix of `γ`. -/
@[simp]
theorem outerAutToGL_mk (b : FreeGroupBasis ι G) (γ : MulAut G) :
    b.outerAutToGL (γ : OuterAut G) = b.autToGL γ := by
  simp [outerAutToGL_def, autToGL_def]

@[simp]
theorem outerAutToGL_ofFreeGroup :
    (ofFreeGroup ι).outerAutToGL = TauCeti.FreeGroup.outerAutToGL (ι := ι) := by
  simp [outerAutToGL_def]

/-- Inner automorphisms act trivially in every free basis. -/
@[simp]
theorem autToGL_conj (b : FreeGroupBasis ι G) (g : G) : b.autToGL (MulAut.conj g) = 1 := by
  rw [← outerAutToGL_mk, OuterAut.mk_conj, map_one]

/-- The outer representation in a finite free basis is surjective. -/
theorem outerAutToGL_surjective (b : FreeGroupBasis ι G) :
    Function.Surjective b.outerAutToGL := by
  rw [outerAutToGL_def, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact TauCeti.FreeGroup.outerAutToGL_surjective.comp (OuterAut.congr b.repr).surjective

/-- The kernel on outer automorphisms is the image of the kernel on automorphisms. -/
theorem ker_outerAutToGL (b : FreeGroupBasis ι G) :
    b.outerAutToGL.ker = b.autToGL.ker.map OuterAut.mk := by
  have h : b.outerAutToGL.comp OuterAut.mk = b.autToGL := MonoidHom.ext b.outerAutToGL_mk
  rw [← h, ← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective _)]

/-- Moving the basis conjugates the matrix of an outer automorphism. -/
theorem outerAutToGL_map (b : FreeGroupBasis ι G) (δ : MulAut G) (γ : OuterAut G) :
    (b.map δ).outerAutToGL γ = (b.autToGL δ)⁻¹ * b.outerAutToGL γ * b.autToGL δ := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
  rw [outerAutToGL_mk, outerAutToGL_mk, autToGL_map]

end FreeGroupBasis

/-- Every automorphism of the abelianization of a finitely generated free group lifts to
an automorphism of the group. -/
theorem IsFreeGroup.abelianizationCongr_surjective (G : Type*) [Group G] [IsFreeGroup G]
    [Group.FG G] : Function.Surjective (fun γ : MulAut G => γ.abelianizationCongr) := by
  classical
  let b := IsFreeGroup.basis G
  have := b.finite_of_fg
  let := Fintype.ofFinite (IsFreeGroup.Generators G)
  intro φ
  have hu : IsUnit (LinearMap.toMatrix b.abelianizationBasis b.abelianizationBasis
      φ.toAdditive.toIntLinearEquiv.toLinearMap) :=
    (LinearMap.isUnit_toMatrix_iff _).mpr
      ((Module.End.isUnit_iff _).mpr φ.toAdditive.toIntLinearEquiv.bijective)
  obtain ⟨M, hM⟩ := hu
  obtain ⟨γ, rfl⟩ := b.autToGL_surjective M
  exact ⟨γ, (b.abelianizationCongr_eq_iff γ φ).mpr hM⟩
