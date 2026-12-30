/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.ReducedLattice.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.RingTheory.WittVector.Units
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Gluing
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.WittVector.Quotient

/-!
# The vector bundle of reductions of a lattice over a perfect scheme

Let `p` be a prime, `k` a commutative ring, and `X` a perfect scheme over `k`. A morphism `x` from
`X` to the Witt vector affine Grassmannian of `GL_n`, as functors on perfect `k`-algebras of
characteristic `p`, gives a finite projective lattice `Λ_U` over the Witt vectors `W(Γ(X, U))` for
every affine open `U` of `X`. These lattices are compatible with restriction, and the reductions
`Γ(X, U) ⊗ Λ_U` are the sections over the affine opens of a vector bundle on `X`.

For example, if `X` represents the Demazure resolution `D_μ`, then the map from `D_μ` to the affine
Grassmannian (`TauCeti.AffineGrassmannian.perfectAlgebraWittDemazureResolutionToLattice`) gives a
vector bundle on `X`, the reduction of the universal lattice. To add a step to the chain of lattices
of a point `y` of `X` is to choose a quotient of prescribed rank of the reduction of the lattice of
`y` (`TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionFiberMap`).

## Main definitions

* `TauCeti.AffineGrassmannian.affineOpenLattice x U`: the lattice `Λ_U`.
* `TauCeti.AffineGrassmannian.reducedLatticeBundle x`: the vector bundle on `X` whose sections over
  an affine open `U` are the reduction of `Λ_U`.
* `TauCeti.AffineGrassmannian.reducedLatticeBundleSectionsEquiv x U`: the identification of its
  sections.
* `TauCeti.AffineGrassmannian.affineOpenLatticeToBundle x U`: the reduction map from `Λ_U` to the
  sections over `U`.

## Main results

* `TauCeti.AffineGrassmannian.awayNatCastBaseChange_affineOpenLattice`: the lattices `Λ_U` are
  compatible with restriction.
* `TauCeti.AffineGrassmannian.reducedLatticeBundleSectionsEquiv_map`: the identification of the
  sections is compatible with restriction between affine opens.
* `TauCeti.AffineGrassmannian.affineOpenLatticeToBundle_surjective`,
  `TauCeti.AffineGrassmannian.ker_affineOpenLatticeToBundle`: the reduction map is surjective, with
  kernel `p Λ_U`.
* `TauCeti.AffineGrassmannian.exists_reducedLatticeBundle_iso`: a sheaf of modules with compatible
  surjections from the lattices `Λ_U` onto its sections, with kernels `p Λ_U`, is the bundle of
  reductions.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open scoped WittVector TensorProduct
open CategoryTheory AlgebraicGeometry CommAlgCat TauCeti.CommAlgCat
  TauCeti.ProjectiveLattice

namespace TauCeti.AffineGrassmannian

universe u

variable {p n : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
  {X : Over (Spec (.of k))} [Scheme.IsPerfect X.left p]
  (x : (perfectPointsFunctor p k).obj X ⟶ perfectAlgebraWittLatticeFunctor p n k)

attribute [local instance] WittVector.constantCoeffAlgebra

/-- The lattice over `W(Γ(X, U))` given by a morphism `x` from a perfect scheme `X` to the Witt
vector affine Grassmannian, for an affine open `U` of `X`. -/
noncomputable def affineOpenLattice (U : X.left.affineOpens) :
    ProjectiveLattice (WittVector p Γ(X.left, U.val))
      (Localization.Away (p : WittVector p Γ(X.left, U.val)))
      (Fin n → Localization.Away (p : WittVector p Γ(X.left, U.val))) :=
  x.app (X.perfectSectionsAlg U.val) (U.property.fromSpecOver (R := k))

/-- The lattice over an affine open `U` is the value of `x` at the point of `X` given by the
inclusion of `U`. -/
theorem affineOpenLattice_def (U : X.left.affineOpens) :
    affineOpenLattice x U =
      x.app (X.perfectSectionsAlg U.val) (U.property.fromSpecOver (R := k)) :=
  (rfl)

/-- The lattice over `V ≤ U` is the base change of the lattice over `U`. -/
@[simp]
theorem awayNatCastBaseChange_affineOpenLattice {U V : X.left.affineOpens} (h : V.val ≤ U.val) :
    (affineOpenLattice x U).awayNatCastBaseChange
        (WittVector.map (X.left.presheaf.map (homOfLE h).op).hom) =
      affineOpenLattice x V := by
  rw [← X.perfectSectionsAlgMap_hom_hom (p := p) h]
  exact (perfectAlgebraWittLatticeFunctor_map_apply (X.perfectSectionsAlgMap h) _).symm.trans <|
    (NatTrans.naturality_apply x _ _).symm.trans <|
      congrArg _ (X.map_perfectSectionsAlgMap_fromSpecOver U.property V.property h)

/-- The reductions `Γ(X, U) ⊗ Λ_U` of the lattices `Λ_U`, with their restriction maps. -/
private noncomputable def reducedLatticeModuleData : AffineModuleData X.left where
  obj U := .of Γ(X.left, U.toOpens)
    (ReducedLattice (affineOpenLattice x ⟨U.toOpens, U.property⟩))
  res {U V} h := ModuleCat.semilinearMapAddEquiv _ _ _ <|
    reducedLatticeMap (Scheme.AffineZariskiSite.restrictHom h).hom
      (awayNatCastBaseChange_affineOpenLattice x (U := ⟨U.toOpens, U.property⟩)
        (V := ⟨V.toOpens, V.property⟩) (Scheme.AffineZariskiSite.toOpens_mono h))
  -- By definition `res h` is `reducedLatticeMap` (`ModuleCat.semilinearMapAddEquiv`), and scalars
  -- act on its target through restriction (`ModuleCat.restrictScalars.smul_def`).
  res_res hVU hWV m := reducedLatticeMap_reducedLatticeMap
    (RingHom.ext fun s ↦ congr($(X.left.presheaf.map_comp
      (homOfLE (Scheme.AffineZariskiSite.toOpens_mono hVU)).op
      (homOfLE (Scheme.AffineZariskiSite.toOpens_mono hWV)).op) s)) _ _ m
  isLocalizedModule U f :=
    isLocalizedModule_of_eq_reducedLatticeMap (.powers f) (U.property.isLocalization_basicOpen f) _
      (.refl _) (fun _ _ ↦ rfl) _ fun _ ↦ rfl

/-- The vector bundle of reductions of a lattice over a perfect scheme `X`, given as a morphism `x`
from `X` to the Witt vector affine Grassmannian: its sections over an affine open `U` are the
reduction `Γ(X, U) ⊗ Λ_U` of the lattice `Λ_U` over `W(Γ(X, U))`. -/
noncomputable def reducedLatticeBundle : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X.left :=
  ⟨(reducedLatticeModuleData x).sheaf, by
    refine (reducedLatticeModuleData x).sheaf.isFiniteLocallyFree_of_finite_projective_sections
      (fun U : X.left.AffineZariskiSite ↦ U.toOpens) (fun U ↦ U.property) ?_ fun U ↦ ?_
    · exact (Scheme.AffineZariskiSite.isOpenCover_toOpens X.left).iSup_eq_top
    · let e : _ ≃ₗ[Γ(X.left, U.toOpens)]
          ReducedLattice (affineOpenLattice x ⟨U.toOpens, U.property⟩) :=
        (reducedLatticeModuleData x).sectionsEquiv U
      exact ⟨.equiv e.symm, .of_equiv e.symm⟩⟩

/-- The sections over an affine open `U` of the bundle of reductions are the reduction of the
lattice over `U`. -/
noncomputable def reducedLatticeBundleSectionsEquiv (U : X.left.affineOpens) :
    Γ((reducedLatticeBundle x).obj, U.val) ≃ₗ[Γ(X.left, U.val)]
      ReducedLattice (affineOpenLattice x U) :=
  -- By definition, a member of `X.left.affineOpens` is a member of `X.left.AffineZariskiSite`.
  (reducedLatticeModuleData x).sectionsEquiv U

/-- Restriction of sections of the bundle of reductions between affine opens `V ⊆ U` is the map of
reductions. -/
@[simp]
theorem reducedLatticeBundleSectionsEquiv_map {U V : X.left.affineOpens} (h : V.val ≤ U.val)
    (s : Γ((reducedLatticeBundle x).obj, U.val)) :
    reducedLatticeBundleSectionsEquiv x V
        ((reducedLatticeBundle x).obj.presheaf.map (homOfLE h).op s) =
      reducedLatticeMap (X.left.presheaf.map (homOfLE h).op).hom
        (awayNatCastBaseChange_affineOpenLattice x h) (reducedLatticeBundleSectionsEquiv x U s) :=
  -- The restriction maps of `reducedLatticeModuleData x` are `reducedLatticeMap`, by definition,
  -- and these compose.
  ((reducedLatticeModuleData x).sectionsEquiv_map_eq_iff (U := U) (V := V) h s _).2
    fun _ _ hWV ↦ (reducedLatticeMap_reducedLatticeMap
      (RingHom.ext fun a ↦ congr($(X.left.presheaf.map_comp (homOfLE h).op
        (homOfLE (Scheme.AffineZariskiSite.toOpens_mono hWV)).op) a)) _ _ _).symm

/-- The reduction map from the lattice over an affine open `U` to the sections over `U` of the
bundle of reductions, `v ↦ 1 ⊗ v`. -/
noncomputable def affineOpenLatticeToBundle (U : X.left.affineOpens) :
    (affineOpenLattice x U).toSubmodule
      →ₛₗ[(WittVector.constantCoeff : WittVector p Γ(X.left, U.val) →+* Γ(X.left, U.val))]
        Γ((reducedLatticeBundle x).obj, U.val) :=
  -- By definition, `W(A)` acts on `A` through `WittVector.constantCoeff`.
  (reducedLatticeBundleSectionsEquiv x U).symm.toLinearMap ∘ₛₗ
    TensorProduct.mkSemilinear (WittVector p Γ(X.left, U.val)) Γ(X.left, U.val)

/-- In the reduction of the lattice over `U`, the section defined by `v` is `1 ⊗ v`. -/
@[simp]
theorem reducedLatticeBundleSectionsEquiv_affineOpenLatticeToBundle (U : X.left.affineOpens)
    (v : (affineOpenLattice x U).toSubmodule) :
    reducedLatticeBundleSectionsEquiv x U (affineOpenLatticeToBundle x U v) = 1 ⊗ₜ v :=
  ((reducedLatticeBundleSectionsEquiv x U).apply_symm_apply _).trans
    (TensorProduct.mkSemilinear_apply ..)

/-- Every section over an affine open `U` of the bundle of reductions is defined by an element of
the lattice over `U`. -/
theorem affineOpenLatticeToBundle_surjective (U : X.left.affineOpens) :
    Function.Surjective (affineOpenLatticeToBundle x U) := fun s ↦ by
  obtain ⟨v, hv⟩ := TensorProduct.mk_surjective (WittVector p Γ(X.left, U.val)) _ Γ(X.left, U.val)
    (WittVector.constantCoeff_surjective p) (reducedLatticeBundleSectionsEquiv x U s)
  exact ⟨v, (reducedLatticeBundleSectionsEquiv x U).injective <|
    (reducedLatticeBundleSectionsEquiv_affineOpenLatticeToBundle x U v).trans hv⟩

/-- An element of the lattice `Λ` over an affine open `U` defines the zero section of the bundle of
reductions exactly when it lies in `p Λ`. -/
theorem ker_affineOpenLatticeToBundle (U : X.left.affineOpens) :
    LinearMap.ker (affineOpenLatticeToBundle x U) =
      Ideal.span {(p : WittVector p Γ(X.left, U.val))} • ⊤ := by
  rw [← WittVector.ker_constantCoeff_of_natCast_eq_zero
    (X.perfectSectionsAlg (p := p) U.val).property.natCast_eq_zero]
  refine .trans ?_ (TensorProduct.ker_mk_one_of_surjective (S := Γ(X.left, U.val))
    (WittVector.constantCoeff_surjective p))
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, TensorProduct.mk_apply,
    ← reducedLatticeBundleSectionsEquiv_affineOpenLatticeToBundle, LinearEquiv.map_eq_zero_iff]

/-- The reduction maps are compatible with restriction to affine opens `V ⊆ U`. -/
@[simp]
theorem map_affineOpenLatticeToBundle {U V : X.left.affineOpens} (h : V.val ≤ U.val)
    (v : (affineOpenLattice x U).toSubmodule) :
    (reducedLatticeBundle x).obj.presheaf.map (homOfLE h).op (affineOpenLatticeToBundle x U v) =
      affineOpenLatticeToBundle x V
        (awayNatCastBaseChangeMap _ (awayNatCastBaseChange_affineOpenLattice x h) v) := by
  refine (reducedLatticeBundleSectionsEquiv x V).injective ?_
  rw [reducedLatticeBundleSectionsEquiv_map,
    reducedLatticeBundleSectionsEquiv_affineOpenLatticeToBundle,
    reducedLatticeBundleSectionsEquiv_affineOpenLatticeToBundle, reducedLatticeMap_tmul, map_one]

/-- **Recognizing the bundle of reductions.** Let `E` be a sheaf of modules on `X`, and for every
affine open `U` let `ρ U` be a surjection from the lattice `Λ_U` onto the sections of `E` over `U`,
semilinear along `W(Γ(X, U)) → Γ(X, U)`, with kernel `p Λ_U`. If these maps are compatible with
restriction, then `E` is isomorphic to the bundle of reductions, and the isomorphism takes the
section defined by `v` to `ρ U v`. -/
theorem exists_reducedLatticeBundle_iso {E : X.left.Modules}
    (ρ : ∀ U : X.left.affineOpens, (affineOpenLattice x U).toSubmodule
      →ₛₗ[(WittVector.constantCoeff : WittVector p Γ(X.left, U.val) →+* Γ(X.left, U.val))]
        Γ(E, U.val))
    (hρ : ∀ U, Function.Surjective (ρ U))
    (hker : ∀ U, LinearMap.ker (ρ U) = Ideal.span {(p : WittVector p Γ(X.left, U.val))} • ⊤)
    (hmap : ∀ {U V : X.left.affineOpens} (h : V.val ≤ U.val)
      (v : (affineOpenLattice x U).toSubmodule),
      E.presheaf.map (homOfLE h).op (ρ U v) =
        ρ V (awayNatCastBaseChangeMap _ (awayNatCastBaseChange_affineOpenLattice x h) v)) :
    ∃ e : (reducedLatticeBundle x).obj ≅ E,
      ∀ U v, e.hom.app U.val (affineOpenLatticeToBundle x U v) = ρ U v := by
  -- Both reduction maps are surjective with the same kernel, so one factors through the other.
  have hφ (U : X.left.affineOpens) : ∃ φ : Γ((reducedLatticeBundle x).obj, U.val)
      →ₗ[Γ(X.left, U.val)] Γ(E, U.val), Function.Bijective φ ∧
        ∀ v, φ (affineOpenLatticeToBundle x U v) = ρ U v := by
    have h {v w} : affineOpenLatticeToBundle x U v = affineOpenLatticeToBundle x U w ↔
        ρ U v = ρ U w := by
      rw [← LinearMap.sub_mem_ker_iff, ← LinearMap.sub_mem_ker_iff,
        ker_affineOpenLatticeToBundle, hker]
    have hs := affineOpenLatticeToBundle_surjective x U
    have hφ (v) : ρ U (Function.surjInv hs (affineOpenLatticeToBundle x U v)) = ρ U v :=
      h.1 (Function.surjInv_eq hs _)
    refine ⟨{ toFun s := ρ U (Function.surjInv hs s), map_add' := ?_, map_smul' := ?_ }, ?_, hφ⟩
    · refine hs.forall₂.2 fun v w ↦ ?_
      rw [← map_add, hφ, hφ, hφ, map_add]
    · intro a
      obtain ⟨a, rfl⟩ := WittVector.constantCoeff_surjective p a
      refine hs.forall.2 fun v ↦ ?_
      rw [← map_smulₛₗ, hφ, hφ, map_smulₛₗ, RingHom.id_apply]
    · exact ⟨hs.forall₂.2 fun v w hvw ↦ h.2 ((hφ v).symm.trans (hvw.trans (hφ w))),
        (hρ U).forall.2 fun v ↦ ⟨_, hφ v⟩⟩
  choose φ hφb hφ using hφ
  have hmap' {U V : X.left.affineOpens} (i : V.val ⟶ U.val)
      (s : Γ((reducedLatticeBundle x).obj, U.val)) :
      φ V ((reducedLatticeBundle x).obj.presheaf.map i.op s) = E.presheaf.map i.op (φ U s) := by
    obtain ⟨v, rfl⟩ := affineOpenLatticeToBundle_surjective x U s
    rw [Subsingleton.elim i (homOfLE i.le), map_affineOpenLatticeToBundle, hφ, hφ, hmap]
  let ψ U := (LinearEquiv.ofBijective (φ U) (hφb U)).symm
  have hψ (U s) : φ U (ψ U s) = s := (LinearEquiv.ofBijective (φ U) (hφb U)).apply_symm_apply s
  let f : (reducedLatticeBundle x).obj ⟶ E :=
    SheafOfModules.homOfIsBasis X.left.isBasis_range_affineOpens φ hmap'
  have hψmap {U V : X.left.affineOpens} (i : V.val ⟶ U.val) (s : Γ(E, U.val)) :
      ψ V (E.presheaf.map i.op s) = (reducedLatticeBundle x).obj.presheaf.map i.op (ψ U s) :=
    (hφb V).injective <| (hψ V _).trans <| (congrArg _ (hψ U s)).symm.trans (hmap' i _).symm
  let g : E ⟶ (reducedLatticeBundle x).obj :=
    SheafOfModules.homOfIsBasis X.left.isBasis_range_affineOpens (fun U ↦ (ψ U).toLinearMap) hψmap
  have hf (U : X.left.affineOpens) (s) : f.app U.val s = φ U s :=
    SheafOfModules.homOfIsBasis_app (M := (reducedLatticeBundle x).obj) (N := E)
      X.left.isBasis_range_affineOpens φ hmap' U s
  have hg (U : X.left.affineOpens) (s) : g.app U.val s = ψ U s :=
    SheafOfModules.homOfIsBasis_app (M := E) (N := (reducedLatticeBundle x).obj)
      X.left.isBasis_range_affineOpens (fun U ↦ (ψ U).toLinearMap) hψmap U s
  refine ⟨⟨f, g, ?_, ?_⟩, fun U v ↦ (hf U _).trans (hφ U v)⟩
  · refine Scheme.Modules.hom_ext_of_isAffineOpen fun U hU ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    exact (hg ⟨U, hU⟩ _).trans ((congrArg _ (hf ⟨U, hU⟩ s)).trans
      ((LinearEquiv.ofBijective _ (hφb ⟨U, hU⟩)).symm_apply_apply s))
  · refine Scheme.Modules.hom_ext_of_isAffineOpen fun U hU ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    exact (hf ⟨U, hU⟩ _).trans ((congrArg _ (hg ⟨U, hU⟩ s)).trans (hψ ⟨U, hU⟩ s))

end TauCeti.AffineGrassmannian
