/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Quadratic.Structure
public import TauCeti.Algebra.Homology.Involution.SymmetricPair

/-!
# Quadratic structures on pairs

Let `J` be a module with involution on `M` over a ring `R`, and write `Q(K) = Hom_R(K, DK)_{hC₂}`
for the complex of quadratic structures of a chain complex `K` of left `R`-modules
(`TauCeti.ModuleWithInvolution.quadraticPairingComplex`).

For a chain map `g : K' ⟶ K`, the *relative complex*
(`TauCeti.ModuleWithInvolution.relativeQuadraticPairingComplex`) is the mapping cone of the pullback
`Q(K) ⟶ Q(K')`. A class in its homology of degree `n + 1` is represented by a cycle `ψ` of `Q(K)` of
degree `n` and an element `δψ` of `Q(K')` of degree `n + 1` which bounds the pullback of `ψ`, up to
sign. For a chain map `f : C ⟶ C'`, take `g = Df : DC' ⟶ DC`. When the bidual maps of `C` and `C'`
are isomorphisms, these classes are Ranicki's `(n + 1)`-dimensional relative quadratic structures
`(δψ, ψ)` on `f`. The homology sequence of the cone
(`HomologicalComplex.homotopyCofiber.homologyδ`) sends the class of `(ψ, δψ)` to its *boundary*
`[ψ]`.

**Symmetrization.** Ranicki's map `1 + T` from quadratic to symmetric structures commutes with
pullbacks, so it induces a map from the relative complex of quadratic structures to that of
symmetric structures (`TauCeti.ModuleWithInvolution.relativeSymmetrization`), compatibly with
boundaries and with maps of pairs.

## Main definitions

* `TauCeti.ModuleWithInvolution.relativeQuadraticPairingComplex`: the relative complex of quadratic
  structures of a chain map.
* `TauCeti.ModuleWithInvolution.relativeQuadraticPairingComplexMap`: the map of relative complexes
  induced by a map of pairs.
* `TauCeti.ModuleWithInvolution.relativeSymmetrization`: symmetrization of relative quadratic
  structures.
* `TauCeti.ModuleWithInvolution.relativeQuadraticOrthogonalSum`: the orthogonal sum of relative
  quadratic structures.

## Main results

* `TauCeti.ModuleWithInvolution.homologyMap_relativeQuadraticPairingComplexMap_comp_homologyδ`:
  naturality of the boundary.
* `TauCeti.ModuleWithInvolution.quasiIso_relativeQuadraticPairingComplexMap`: homotopy invariance of
  the relative complex.
* `TauCeti.ModuleWithInvolution.homologyδ_homologyMap_relativeSymmetrization`: the boundary of a
  symmetrization is the symmetrization of the boundary.
* `TauCeti.ModuleWithInvolution.homologyδ_relativeQuadraticOrthogonalSum`: the boundary of an
  orthogonal sum is the orthogonal sum of the boundaries.
* `TauCeti.ModuleWithInvolution.homologyMap_relativeSymmetrization_relativeQuadraticOrthogonalSum`:
  symmetrization preserves orthogonal sums.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1 (relative `Q`-groups) and §3 (quadratic pairs).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M)

/-! ### The relative complex -/

section Relative

variable {K K' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The **relative complex of quadratic structures** of a chain map `g : K' ⟶ K`: the mapping cone
of the pullback `Hom_R(K, DK)_{hC₂} ⟶ Hom_R(K', DK')_{hC₂}` along `g`. In degree `n + 1` it consists
of pairs `(ψ, δψ)` of an element `ψ` of `Hom_R(K, DK)_{hC₂}` of degree `n` and an element `δψ` of
`Hom_R(K', DK')_{hC₂}` of degree `n + 1`. It is an abbreviation, so that the API of mapping cones
applies to it. -/
abbrev relativeQuadraticPairingComplex (g : K' ⟶ K) : ChainComplex AddCommGrpCat.{v} ℤ :=
  homotopyCofiber (J.quadraticPairingComplexMap g)

/-- **Relative symmetrization**: the map from the relative complex of quadratic structures of
`g : K' ⟶ K` to that of symmetric structures which is Ranicki's map `1 + T` on both components. -/
def relativeSymmetrization (g : K' ⟶ K) :
    J.relativeQuadraticPairingComplex g ⟶ J.relativeSymmetricPairingComplex g :=
  homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, rfl⟩)
    (Arrow.homMk (J.symmetrization K) (J.symmetrization K') (by simp))

/-- On the quadratic structures on `K'`, relative symmetrization is symmetrization. -/
@[reassoc (attr := simp)]
theorem inr_relativeSymmetrization (g : K' ⟶ K) :
    homotopyCofiber.inr (J.quadraticPairingComplexMap g) ≫ J.relativeSymmetrization g =
      J.symmetrization K' ≫ homotopyCofiber.inr (J.symmetricPairingComplexMap g) :=
  homotopyCofiber.inr_mapArrowHom _ _ _ _

/-- On the quadratic structures on `K'` in each degree, relative symmetrization is
symmetrization. -/
@[reassoc (attr := simp)]
theorem inrX_relativeSymmetrization_f (g : K' ⟶ K) (n : ℤ) :
    homotopyCofiber.inrX (J.quadraticPairingComplexMap g) n ≫ (J.relativeSymmetrization g).f n =
      (J.symmetrization K').f n ≫ homotopyCofiber.inrX (J.symmetricPairingComplexMap g) n :=
  homotopyCofiber.inrX_mapArrowHom_f _ _ _ _ _

/-- On the quadratic structures on `K` in each degree, relative symmetrization is
symmetrization. -/
@[reassoc (attr := simp)]
theorem inlX_relativeSymmetrization_f (g : K' ⟶ K) {m n : ℤ} (hnm : (down ℤ).Rel n m) :
    homotopyCofiber.inlX (J.quadraticPairingComplexMap g) m n hnm ≫
        (J.relativeSymmetrization g).f n =
      (J.symmetrization K).f m ≫
        homotopyCofiber.inlX (J.symmetricPairingComplexMap g) m n hnm :=
  homotopyCofiber.inlX_mapArrowHom_f _ _ _ _ _ _ _

/-- The component on `K'` of a relative symmetrization is the symmetrization of the component on
`K'`. -/
@[reassoc (attr := simp)]
theorem relativeSymmetrization_f_sndX (g : K' ⟶ K) (n : ℤ) :
    (J.relativeSymmetrization g).f n ≫
        homotopyCofiber.sndX (J.symmetricPairingComplexMap g) n =
      homotopyCofiber.sndX (J.quadraticPairingComplexMap g) n ≫ (J.symmetrization K').f n :=
  homotopyCofiber.mapArrowHom_f_sndX _ _ _ _ _

/-- The component on `K` of a relative symmetrization is the symmetrization of the component on
`K`. -/
@[reassoc (attr := simp)]
theorem relativeSymmetrization_f_fstX (g : K' ⟶ K) {m n : ℤ} (hnm : (down ℤ).Rel n m) :
    (J.relativeSymmetrization g).f n ≫
        homotopyCofiber.fstX (J.symmetricPairingComplexMap g) n m hnm =
      homotopyCofiber.fstX (J.quadraticPairingComplexMap g) n m hnm ≫ (J.symmetrization K).f m :=
  homotopyCofiber.mapArrowHom_f_fstX _ _ _ _ _ _ _

/-- **The boundary of a symmetrization** of a relative quadratic structure is the symmetrization of
its boundary. -/
theorem homologyδ_homologyMap_relativeSymmetrization (g : K' ⟶ K) {m n : ℤ}
    (hmn : (down ℤ).Rel m n) (η : (J.relativeQuadraticPairingComplex g).homology m) :
    (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩)
        m n hmn).hom ((homologyMap (J.relativeSymmetrization g) m).hom η) =
      (homologyMap (J.symmetrization K) n).hom
        ((homotopyCofiber.homologyδ (J.quadraticPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩)
          m n hmn).hom η) :=
  congr($(homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ (J.quadraticPairingComplexMap g)
    (fun j ↦ ⟨j + 1, rfl⟩) (J.symmetricPairingComplexMap g)
      (Arrow.homMk (J.symmetrization K) (J.symmetrization K') (by simp)) m n hmn).hom η)

end Relative

/-! ### Naturality -/

section Naturality

variable {C C' B B' : ChainComplex (ModuleCat.{v} R) ℤ} {f : C ⟶ C'} {f₁ : B ⟶ B'}

/-- The map of relative complexes of quadratic structures induced by a map of pairs, that is, a
commutative square `α` from `f : C ⟶ C'` to `f₁ : B ⟶ B'`: the pullback of quadratic structures
along the duals of the two components of `α`. -/
def relativeQuadraticPairingComplexMap (α : Arrow.mk f ⟶ Arrow.mk f₁) :
    J.relativeQuadraticPairingComplex (J.formDualComplexMap f) ⟶
      J.relativeQuadraticPairingComplex (J.formDualComplexMap f₁) :=
  homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, rfl⟩)
    (Arrow.homMk (J.quadraticPairingComplexMap (J.formDualComplexMap α.left))
      (J.quadraticPairingComplexMap (J.formDualComplexMap α.right)) (by
        simp only [Arrow.mk_hom, ← quadraticPairingComplexMap_comp, ← formDualComplexMap_comp,
          Arrow.w_mk]))

/-- On the quadratic structures on `C'`, the map of relative complexes induced by `α` is the
pullback along the dual of `C' ⟶ B'`. -/
@[reassoc (attr := simp)]
theorem inr_relativeQuadraticPairingComplexMap (α : Arrow.mk f ⟶ Arrow.mk f₁) :
    homotopyCofiber.inr (J.quadraticPairingComplexMap (J.formDualComplexMap f)) ≫
        J.relativeQuadraticPairingComplexMap α =
      J.quadraticPairingComplexMap (J.formDualComplexMap α.right) ≫
        homotopyCofiber.inr (J.quadraticPairingComplexMap (J.formDualComplexMap f₁)) :=
  homotopyCofiber.inr_mapArrowHom _ _ _ _

/-- On the quadratic structures on `C'` in each degree, the map of relative complexes induced by `α`
is the pullback along the dual of `C' ⟶ B'`. -/
@[reassoc (attr := simp)]
theorem inrX_relativeQuadraticPairingComplexMap_f (α : Arrow.mk f ⟶ Arrow.mk f₁) (n : ℤ) :
    homotopyCofiber.inrX (J.quadraticPairingComplexMap (J.formDualComplexMap f)) n ≫
        (J.relativeQuadraticPairingComplexMap α).f n =
      (J.quadraticPairingComplexMap (J.formDualComplexMap α.right)).f n ≫
        homotopyCofiber.inrX (J.quadraticPairingComplexMap (J.formDualComplexMap f₁)) n :=
  homotopyCofiber.inrX_mapArrowHom_f _ _ _ _ _

/-- On the quadratic structures on `C` in each degree, the map of relative complexes induced by `α`
is the pullback along the dual of `C ⟶ B`. -/
@[reassoc (attr := simp)]
theorem inlX_relativeQuadraticPairingComplexMap_f (α : Arrow.mk f ⟶ Arrow.mk f₁) {m n : ℤ}
    (hnm : (down ℤ).Rel n m) :
    homotopyCofiber.inlX (J.quadraticPairingComplexMap (J.formDualComplexMap f)) m n hnm ≫
        (J.relativeQuadraticPairingComplexMap α).f n =
      (J.quadraticPairingComplexMap (J.formDualComplexMap α.left)).f m ≫
        homotopyCofiber.inlX (J.quadraticPairingComplexMap (J.formDualComplexMap f₁)) m n hnm :=
  homotopyCofiber.inlX_mapArrowHom_f _ _ _ _ _ _ _

/-- The component on `B'` of the image under the map of relative complexes induced by `α`. -/
@[reassoc (attr := simp)]
theorem relativeQuadraticPairingComplexMap_f_sndX (α : Arrow.mk f ⟶ Arrow.mk f₁) (n : ℤ) :
    (J.relativeQuadraticPairingComplexMap α).f n ≫
        homotopyCofiber.sndX (J.quadraticPairingComplexMap (J.formDualComplexMap f₁)) n =
      homotopyCofiber.sndX (J.quadraticPairingComplexMap (J.formDualComplexMap f)) n ≫
        (J.quadraticPairingComplexMap (J.formDualComplexMap α.right)).f n :=
  homotopyCofiber.mapArrowHom_f_sndX _ _ _ _ _

/-- The component on `B` of the image under the map of relative complexes induced by `α`. -/
@[reassoc (attr := simp)]
theorem relativeQuadraticPairingComplexMap_f_fstX (α : Arrow.mk f ⟶ Arrow.mk f₁) {m n : ℤ}
    (hnm : (down ℤ).Rel n m) :
    (J.relativeQuadraticPairingComplexMap α).f n ≫
        homotopyCofiber.fstX (J.quadraticPairingComplexMap (J.formDualComplexMap f₁)) n m hnm =
      homotopyCofiber.fstX (J.quadraticPairingComplexMap (J.formDualComplexMap f)) n m hnm ≫
        (J.quadraticPairingComplexMap (J.formDualComplexMap α.left)).f m :=
  homotopyCofiber.mapArrowHom_f_fstX _ _ _ _ _ _ _

variable (f) in
/-- The identity of a pair induces the identity of its relative complex. -/
@[simp]
theorem relativeQuadraticPairingComplexMap_id :
    J.relativeQuadraticPairingComplexMap (𝟙 (Arrow.mk f)) = 𝟙 _ := by
  ext n : 1
  refine homotopyCofiber.ext_to_X (J.quadraticPairingComplexMap (J.formDualComplexMap f))
    n (n - 1) (by simp) ?_ ?_ <;> simp

/-- The zero map of pairs induces the zero map of relative complexes. -/
@[simp]
theorem relativeQuadraticPairingComplexMap_zero :
    J.relativeQuadraticPairingComplexMap (0 : Arrow.mk f ⟶ Arrow.mk f₁) = 0 := by
  ext n : 1
  refine homotopyCofiber.ext_from_X (J.quadraticPairingComplexMap (J.formDualComplexMap f))
    (n - 1) n (by simp) ?_ ?_ <;> simp

/-- A composite of maps of pairs induces the composite of the maps of relative complexes. -/
@[reassoc]
theorem relativeQuadraticPairingComplexMap_comp {A A' : ChainComplex (ModuleCat.{v} R) ℤ}
    {f₂ : A ⟶ A'} (α : Arrow.mk f ⟶ Arrow.mk f₁) (β : Arrow.mk f₁ ⟶ Arrow.mk f₂) :
    J.relativeQuadraticPairingComplexMap (α ≫ β) =
      J.relativeQuadraticPairingComplexMap α ≫ J.relativeQuadraticPairingComplexMap β := by
  ext n : 1
  refine homotopyCofiber.ext_to_X (J.quadraticPairingComplexMap (J.formDualComplexMap f₂))
    n (n - 1) (by simp) ?_ ?_ <;> simp [quadraticPairingComplexMap_comp]

/-- **Naturality of the boundary.** The boundary of the image of a relative quadratic structure
under the map of relative complexes induced by `α` is the pullback of its boundary along the dual of
`C ⟶ B`. -/
@[reassoc]
theorem homologyMap_relativeQuadraticPairingComplexMap_comp_homologyδ
    (α : Arrow.mk f ⟶ Arrow.mk f₁) {l m : ℤ} (hlm : (down ℤ).Rel m l) :
    homologyMap (J.relativeQuadraticPairingComplexMap α) m ≫
        homotopyCofiber.homologyδ (J.quadraticPairingComplexMap (J.formDualComplexMap f₁))
          (fun j ↦ ⟨j + 1, rfl⟩) m l hlm =
      homotopyCofiber.homologyδ (J.quadraticPairingComplexMap (J.formDualComplexMap f))
          (fun j ↦ ⟨j + 1, rfl⟩) m l hlm ≫
        homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap α.left)) l :=
  homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ _ _ _ _ _ _ _

/-- **Homotopy invariance of the relative complex.** A map of pairs whose components are homotopy
equivalences induces a quasi-isomorphism of relative complexes of quadratic structures. -/
theorem quasiIso_relativeQuadraticPairingComplexMap (α : Arrow.mk f ⟶ Arrow.mk f₁)
    (hl : homotopyEquivalences _ _ α.left) (hr : homotopyEquivalences _ _ α.right) :
    QuasiIso (J.relativeQuadraticPairingComplexMap α) := by
  have h {K L : ChainComplex (ModuleCat.{v} R) ℤ} {φ : K ⟶ L} (hφ : homotopyEquivalences _ _ φ) :
      QuasiIso (J.quadraticPairingComplexMap (J.formDualComplexMap φ)) := by
    obtain ⟨e, rfl⟩ := hφ
    exact J.quasiIso_quadraticPairingComplexMap_formDualComplexMap e
  -- The map of relative complexes is defined as the map of mapping cones given by the square `β`.
  let β : Arrow.mk (J.quadraticPairingComplexMap (J.formDualComplexMap f)) ⟶
      Arrow.mk (J.quadraticPairingComplexMap (J.formDualComplexMap f₁)) :=
    Arrow.homMk (J.quadraticPairingComplexMap (J.formDualComplexMap α.left))
      (J.quadraticPairingComplexMap (J.formDualComplexMap α.right)) (by
        simp only [Arrow.mk_hom, ← quadraticPairingComplexMap_comp, ← formDualComplexMap_comp,
          Arrow.w_mk])
  have : QuasiIso β.left := h hl
  have : QuasiIso β.right := h hr
  exact homotopyCofiber.quasiIso_mapArrowHom _ _ _ β

/-- Relative symmetrization is natural in maps of pairs. -/
@[reassoc (attr := simp)]
theorem relativeQuadraticPairingComplexMap_comp_relativeSymmetrization
    (α : Arrow.mk f ⟶ Arrow.mk f₁) :
    J.relativeQuadraticPairingComplexMap α ≫
        J.relativeSymmetrization (J.formDualComplexMap f₁) =
      J.relativeSymmetrization (J.formDualComplexMap f) ≫
        J.relativeSymmetricPairingComplexMap α := by
  have h {K L : ChainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) (n : ℤ) :=
    congr(($(J.quadraticPairingComplexMap_comp_symmetrization φ)).f n)
  simp only [HomologicalComplex.comp_f] at h
  ext n : 1
  refine homotopyCofiber.ext_to_X (J.symmetricPairingComplexMap (J.formDualComplexMap f₁))
    n (n - 1) (by simp) ?_ ?_ <;> simp [h]

/-- Symmetrization of relative quadratic classes commutes with the maps induced by maps of pairs. -/
theorem homologyMap_relativeSymmetrization_homologyMap_relativeQuadraticPairingComplexMap
    (α : Arrow.mk f ⟶ Arrow.mk f₁) {m : ℤ}
    (η : (J.relativeQuadraticPairingComplex (J.formDualComplexMap f)).homology m) :
    (homologyMap (J.relativeSymmetrization (J.formDualComplexMap f₁)) m).hom
        ((homologyMap (J.relativeQuadraticPairingComplexMap α) m).hom η) =
      (homologyMap (J.relativeSymmetricPairingComplexMap α) m).hom
        ((homologyMap (J.relativeSymmetrization (J.formDualComplexMap f)) m).hom η) := by
  rw [← AddCommGrpCat.comp_apply, ← homologyMap_comp,
    relativeQuadraticPairingComplexMap_comp_relativeSymmetrization, homologyMap_comp,
    AddCommGrpCat.comp_apply]

end Naturality

/-! ### Orthogonal sums -/

section OrthogonalSum

variable {J} {C₁ C₁' C₂ C₂' : ChainComplex (ModuleCat.{v} R) ℤ} {f₁ : C₁ ⟶ C₁'} {f₂ : C₂ ⟶ C₂'}
  {m n : ℤ} (η₁ : (J.relativeQuadraticPairingComplex (J.formDualComplexMap f₁)).homology m)
  (η₂ : (J.relativeQuadraticPairingComplex (J.formDualComplexMap f₂)).homology m)

/-- The **orthogonal sum** of relative quadratic structures on `f₁` and `f₂`, a relative quadratic
structure on `f₁ ⊞ f₂`. -/
def relativeQuadraticOrthogonalSum :
    (J.relativeQuadraticPairingComplex (J.formDualComplexMap (biprod.map f₁ f₂))).homology m :=
  (homologyMap (J.relativeQuadraticPairingComplexMap (Arrow.biprodInl f₁ f₂)) m).hom η₁ +
    (homologyMap (J.relativeQuadraticPairingComplexMap (Arrow.biprodInr f₁ f₂)) m).hom η₂

/-- The orthogonal sum of `η₁` and `η₂` is the sum of their images under the maps of relative
complexes induced by the inclusions of `f₁` and `f₂` into `f₁ ⊞ f₂`. -/
theorem relativeQuadraticOrthogonalSum_def :
    relativeQuadraticOrthogonalSum η₁ η₂ =
      (homologyMap (J.relativeQuadraticPairingComplexMap (Arrow.biprodInl f₁ f₂)) m).hom η₁ +
        (homologyMap (J.relativeQuadraticPairingComplexMap (Arrow.biprodInr f₁ f₂)) m).hom η₂ :=
  (rfl)

/-- The image of an orthogonal sum under the map of relative complexes induced by `α` is the sum of
the images of the two summands under the maps induced by the components of `α`. -/
theorem homologyMap_relativeQuadraticPairingComplexMap_relativeQuadraticOrthogonalSum
    {B B' : ChainComplex (ModuleCat.{v} R) ℤ} {f : B ⟶ B'}
    (α : Arrow.mk (biprod.map f₁ f₂) ⟶ Arrow.mk f) :
    (homologyMap (J.relativeQuadraticPairingComplexMap α) m).hom
        (relativeQuadraticOrthogonalSum η₁ η₂) =
      (homologyMap (J.relativeQuadraticPairingComplexMap (Arrow.biprodInl f₁ f₂ ≫ α)) m).hom η₁ +
        (homologyMap (J.relativeQuadraticPairingComplexMap
          (Arrow.biprodInr f₁ f₂ ≫ α)) m).hom η₂ := by
  simp only [relativeQuadraticOrthogonalSum_def, map_add, relativeQuadraticPairingComplexMap_comp,
    homologyMap_comp, AddCommGrpCat.comp_apply]

/-- The boundary of an orthogonal sum is the orthogonal sum of the boundaries. -/
theorem homologyδ_relativeQuadraticOrthogonalSum (hmn : (down ℤ).Rel m n) :
    (homotopyCofiber.homologyδ (J.quadraticPairingComplexMap (J.formDualComplexMap
        (biprod.map f₁ f₂))) (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom
          (relativeQuadraticOrthogonalSum η₁ η₂) =
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom
          ((homotopyCofiber.homologyδ (J.quadraticPairingComplexMap (J.formDualComplexMap f₁))
            (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom η₁) +
        (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom
          ((homotopyCofiber.homologyδ (J.quadraticPairingComplexMap (J.formDualComplexMap f₂))
            (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom η₂) := by
  rw [relativeQuadraticOrthogonalSum_def, map_add]
  -- The components on the sources of `Arrow.biprodInl` and `Arrow.biprodInr` are `biprod.inl` and
  -- `biprod.inr` by definition.
  exact congrArg₂ (· + ·)
    congr($(J.homologyMap_relativeQuadraticPairingComplexMap_comp_homologyδ
      (Arrow.biprodInl f₁ f₂) hmn).hom η₁)
    congr($(J.homologyMap_relativeQuadraticPairingComplexMap_comp_homologyδ
      (Arrow.biprodInr f₁ f₂) hmn).hom η₂)

/-- **Symmetrization preserves orthogonal sums** of relative quadratic structures. -/
theorem homologyMap_relativeSymmetrization_relativeQuadraticOrthogonalSum :
    (homologyMap (J.relativeSymmetrization (J.formDualComplexMap (biprod.map f₁ f₂))) m).hom
        (relativeQuadraticOrthogonalSum η₁ η₂) =
      relativeOrthogonalSum
        ((homologyMap (J.relativeSymmetrization (J.formDualComplexMap f₁)) m).hom η₁)
        ((homologyMap (J.relativeSymmetrization (J.formDualComplexMap f₂)) m).hom η₂) := by
  rw [relativeQuadraticOrthogonalSum_def, relativeOrthogonalSum_def, map_add,
    homologyMap_relativeSymmetrization_homologyMap_relativeQuadraticPairingComplexMap,
    homologyMap_relativeSymmetrization_homologyMap_relativeQuadraticPairingComplexMap]

end OrthogonalSum

end TauCeti.ModuleWithInvolution
