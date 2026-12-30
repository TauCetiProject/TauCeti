/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.GroupAction.Linearization.Pullback
public import TauCeti.CategoryTheory.Sites.Descent.IsPullback
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.HomGluing
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Equivariant descent along a torsor

Let `G` be a monoid scheme over `S` acting on an `S`-scheme `X`, and let `p : X ⟶ Y` be a
`G`-invariant morphism. Pullback along `p` is a functor from sheaves of modules on `Y` to
`G`-linearised sheaves of modules on `X`
(`TauCeti.SchemeAction.LinearizedModules.invariantPullback`). This file proves that when the action
`a` and the projection `pr₂ : G × X ⟶ X` form the kernel pair of `p` and `p` generates a covering
sieve for the fpqc topology,
`M ↦ p^* M` is an equivalence from quasi-coherent sheaves on `Y` to `G`-linearised quasi-coherent
sheaves on `X`. It restricts to an equivalence for finite locally free sheaves and for invertible
sheaves.

The main example is the structure morphism `P ⟶ S` of a torsor under a group scheme `G` for a
topology contained in the fpqc topology. The group scheme need not be affine, flat or smooth.
Milne's Lemma 3.1(a) treats vector bundles when `S` is an algebraic variety over a field `k` and
the torsor is under an algebraic group over `k`.

Under these hypotheses `G × X` with `a` and `pr₂` is itself the fibre product `X ×_Y X`, and
`G × G × X` is the threefold fibre product, so a linearisation is a descent datum along `p`.

## Main results

* `TauCeti.SchemeAction.LinearizedModules.descentData`: the datum on the action kernel pair,
  without any covering assumption.
* `CategoryTheory.IsKernelPair.isEquivalence_invariantPullback_quasicoherentSheaf`: descent of
  linearised quasi-coherent sheaves, also for `LinearizedFiniteLocallyFreeSheaf` and
  `LinearizedInvertibleSheaf`.
* `TauCeti.SchemeAction.LinearizedQuasicoherentSheaf.isEquivalence_invariantPullback_of_isTorsor`:
  the case of a torsor, also for the other two categories.

## References

The construction is adapted from Richard Eager's unpublished Lean formalization of Grassmannians.

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*, in
  *Automorphic Forms, Shimura Varieties, and L-functions, Vol. I*, Perspectives in Mathematics 10,
  Academic Press (1990), Chapter III, Lemma 3.1(a).
* [The Stacks project, Proposition 35.5.2 (023T)](https://stacks.math.columbia.edu/tag/023T):
  descent of quasi-coherent modules.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.SchemeAction

variable {S : Scheme.{u}} {G : Over S} [MonObj G] {X : Over S} [ModObj G X]
  {Y : Scheme.{u}} {p : X.left ⟶ Y}

section Descent

variable (A : LinearizedModules G X)

/-- The descent datum of a linearised sheaf along a morphism `p` whose kernel pair is given by the
action and the projection. Its unit and cocycle conditions are those of the linearisation.

The definition is exposed because `descentData_hom` needs the components to be definitionally
equal to `A.obj` for the morphism equality to be well typed. -/
@[expose]
def LinearizedModules.descentData (H : IsKernelPair p γ[G,X].left (snd G X).left) :
    modulesPseudofunctor.DescentData (fun _ : Unit ↦ p) :=
  -- The maps are read off the cocycle condition, where they appear unfolded. Giving them again
  -- would make Lean compare the two forms inside compositions of maps of modules, and time out.
  .ofIsKernelPair (by exact H)
    (by
      -- `G × G × X` is the threefold fibre product of `X` over `Y`, with the maps
      -- `(g, h, x) ↦ (g, h • x)` and `(g, h, x) ↦ (h, x)` to `G × X`.
      have hT : IsPullback ((α_ G G X).hom ≫ G ◁ γ[G,X]).left
          ((α_ G G X).hom ≫ snd G (G ⊗ X)).left (snd G X).left γ[G,X].left :=
        (Over.isPullback_whiskerLeft G γ[G,X]).flip.of_iso (asIso (α_ G G X).hom.left).symm
          (.refl _) (.refl _) (.refl _) (by simp) (by simp) (by simp) (by simp)
      exact hT)
    _ _ _ _ _ _ (by exact one_smul_left G X) (by exact one_snd_left G X) _
    ((modulesPullHom_eq_id_iff _).mp A.linearization.unit)
    ((modulesPullHom_comp_modulesPullHom_eq_iff _ _ _).mp A.linearization.cocycle)

open LinearizedModules

/-- Every component of the descent datum along the kernel pair is the underlying module. -/
@[simp]
lemma LinearizedModules.descentData_obj (H : IsKernelPair p γ[G,X].left (snd G X).left)
    (i : Unit) : (A.descentData H).obj i = A.obj :=
  Pseudofunctor.DescentData.ofIsKernelPair_obj ..

/-- The transition morphism of `A.descentData H` on `G × X` is the linearisation of `A`. -/
@[simp↓]
lemma LinearizedModules.descentData_hom (H : IsKernelPair p γ[G,X].left (snd G X).left)
    (i j : Unit) (q : (G ⊗ X).left ⟶ Y) (hq : γ[G,X].left ≫ p = q) :
    (A.descentData H).hom q (i₁ := i) (i₂ := j) γ[G,X].left (snd G X).left hq
      (H.w.symm.trans hq) = A.linearization.iso.hom :=
  Pseudofunctor.DescentData.ofIsKernelPair_hom ..

variable (H : IsKernelPair p γ[G,X].left (snd G X).left)
  (hc : Sieve.ofArrows _ (fun _ : Unit ↦ p) ∈ Scheme.fpqcTopology Y)

include hc in
/-- Suppose `p` generates a covering sieve for the fpqc topology and the action and projection
form its kernel pair. An equivariant morphism between pullbacks of quasi-coherent modules
descends along `p`. -/
private lemma exists_invariantPullback_map_eq {M N : Y.Modules} (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent)
    (φ : (LinearizedModules.invariantPullback (G := G) p H.w).obj M ⟶
      (LinearizedModules.invariantPullback (G := G) p H.w).obj N) :
    ∃ f : M ⟶ N, (LinearizedModules.invariantPullback p H.w).map f = φ := by
  have hφ := φ.comm.symm
  simp only [LinearizedModules.invariantPullback_obj_linearization, Linearization.ofInvariant_iso,
    Iso.app_hom] at hφ
  obtain ⟨f, hf, -⟩ := existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology
    (fun _ : Unit ↦ p) hc (fun _ ↦ φ.hom) (fun _ _ ↦ H) (fun _ _ ↦ hφ)
  exact ⟨f, LinearizedModules.hom_ext
    ((LinearizedModules.invariantPullback_map_hom p H.w f).trans (hf ()))⟩

/-- The component of a descent isomorphism intertwines the canonical linearisation with
the transition on the action kernel pair. -/
private lemma invariantPullback_isoApp_hom_comm {M : Y.Modules}
    {D : modulesPseudofunctor.DescentData (fun _ : Unit ↦ p)}
    (e : (modulesPseudofunctor.toDescentData fun _ : Unit ↦ p).obj M ≅ D) :
    ((LinearizedModules.invariantPullback (G := G) p H.w).obj M).linearization.iso.hom ≫
      (pullback (snd G X).left).map (Pseudofunctor.DescentData.isoApp e ()).hom =
    (pullback γ[G,X].left).map (Pseudofunctor.DescentData.isoApp e ()).hom ≫
      D.hom (γ[G,X].left ≫ p) (i₁ := ()) (i₂ := ()) γ[G,X].left (snd G X).left rfl H.w.symm := by
  -- Keeping the target datum abstract avoids reducing its construction under both pullbacks.
  have h := Pseudofunctor.DescentData.isoApp_hom_comm e _ (i₁ := ()) (i₂ := ())
    γ[G,X].left (snd G X).left rfl H.w.symm
  rw [modulesPseudofunctor_toDescentData_obj_hom] at h
  rw [LinearizedModules.invariantPullback_obj_linearization, Linearization.ofInvariant_iso,
    Iso.app_hom]
  exact h.symm

/-- A sheaf `M` on `Y` whose canonical descent datum along `p` is that of `A` has pullback `A`. -/
private def invariantPullbackObjIsoOfDescentData {M : Y.Modules}
    (e : (modulesPseudofunctor.toDescentData fun _ : Unit ↦ p).obj M ≅ descentData A H) :
    (LinearizedModules.invariantPullback (G := G) p H.w).obj M ≅ A :=
  LinearizedModules.isoMk (Pseudofunctor.DescentData.isoApp e ()) (by
    exact (invariantPullback_isoApp_hom_comm (D := A.descentData H) H e).trans
      (congrArg (_ ≫ ·) (descentData_hom A H () () _ rfl)))

include hc in
/-- Suppose `p` generates a covering sieve for the fpqc topology and the action and projection
form its kernel pair. Let `P` and `Q` imply quasi-coherence, with `Q` closed under isomorphisms.
If a quasi-coherent module has `P` exactly when its pullback has `Q`, then `M ↦ p^* M` is an
equivalence from the sheaves with `P` to the linearised sheaves with `Q`. -/
private lemma isEquivalence_lift {P : ObjectProperty Y.Modules} {Q : ObjectProperty X.left.Modules}
    [Q.IsClosedUnderIsomorphisms] (hP : ∀ M, P M → M.IsQuasicoherent)
    (hQ : ∀ M, Q M → M.IsQuasicoherent)
    (hPQ : ∀ (M : Y.Modules) [M.IsQuasicoherent], Q ((pullback p).obj M) → P M)
    (hl : ∀ M : P.FullSubcategory, Q.inverseImage (LinearizedModules.forget G X)
      ((P.ι ⋙ LinearizedModules.invariantPullback p H.w).obj M)) :
    (ObjectProperty.lift _ (P.ι ⋙ LinearizedModules.invariantPullback p H.w) hl).IsEquivalence where
  faithful := ⟨fun {M N f g} h ↦ by
    apply ObjectProperty.hom_ext
    apply Scheme.Modules.Hom.ext_of_fpqc _ _ (fun _ : Unit ↦ p) hc
    intro _
    rw [← LinearizedModules.invariantPullback_map_hom p H.w,
      ← LinearizedModules.invariantPullback_map_hom p H.w]
    exact congrArg LinearizedModules.Hom.hom (congrArg InducedCategory.Hom.hom h)⟩
  full := ⟨fun {M N} φ ↦ by
    obtain ⟨f, hf⟩ :=
      exists_invariantPullback_map_eq H hc (hP _ M.property) (hP _ N.property) φ.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun A ↦ by
    obtain ⟨M, ⟨e⟩⟩ := exists_quasicoherentSheaf_nonempty_iso_of_mem_fpqcTopology _ hc
      (descentData A.obj H) fun _ ↦ hQ _ A.property
    have : M.obj.IsQuasicoherent := M.property
    let e' := invariantPullbackObjIsoOfDescentData A.obj H e
    refine ⟨⟨M.obj, hPQ M.obj ?_⟩, ⟨ObjectProperty.isoMk _ e'⟩⟩
    exact Q.prop_of_iso (((LinearizedModules.forget G X).mapIso e').symm ≪≫
      (LinearizedModules.invariantPullbackCompForgetIso (G := G) p H.w).app M.obj) A.property⟩

/-- **Equivariant descent for quasi-coherent sheaves.** Suppose `p : X ⟶ Y` generates a covering
sieve for the fpqc topology and its kernel pair is given by the action and the projection `G × X ⟶
X`. Then `M ↦ p^* M` is an equivalence from the quasi-coherent sheaves on `Y` to the
`G`-linearised quasi-coherent sheaves on `X`. -/
theorem _root_.CategoryTheory.IsKernelPair.isEquivalence_invariantPullback_quasicoherentSheaf
    (hc : Sieve.ofArrows _ (fun _ : Unit ↦ p) ∈ Scheme.fpqcTopology Y) :
    (LinearizedQuasicoherentSheaf.invariantPullback (G := G) p H.w).IsEquivalence :=
  isEquivalence_lift H hc
    (P := Scheme.Modules.isQuasicoherent Y)
    (Q := Scheme.Modules.isQuasicoherent X.left)
    (fun _ h ↦ h) (fun _ h ↦ h)
    (fun _ hM _ ↦ hM) _

/-- **Equivariant descent for finite locally free sheaves.** Suppose `p : X ⟶ Y` generates a
covering sieve for the fpqc topology and its kernel pair is given by the action and the projection
`G × X ⟶ X`. Then `M ↦ p^* M` is an equivalence from the finite locally free sheaves on `Y` to the
`G`-linearised finite locally free sheaves on `X`. -/
theorem _root_.CategoryTheory.IsKernelPair.isEquivalence_invariantPullback_finiteLocallyFreeSheaf
    (hc : Sieve.ofArrows _ (fun _ : Unit ↦ p) ∈ Scheme.fpqcTopology Y) :
    (LinearizedFiniteLocallyFreeSheaf.invariantPullback (G := G) p H.w).IsEquivalence :=
  isEquivalence_lift H hc (fun M h ↦ M.isQuasicoherent_of_isFiniteLocallyFree h)
    (fun M h ↦ M.isQuasicoherent_of_isFiniteLocallyFree h)
    (fun M _ h ↦ (isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
      (fun _ : Unit ↦ p) hc M).mpr fun _ ↦ h) _

/-- **Equivariant descent for invertible sheaves.** Suppose `p : X ⟶ Y` generates a covering sieve
for the fpqc topology and its kernel pair is given by the action and the projection `G × X ⟶ X`.
Then `M ↦ p^* M` is an equivalence from the invertible sheaves on `Y` to the `G`-linearised
invertible sheaves on `X`. -/
theorem _root_.CategoryTheory.IsKernelPair.isEquivalence_invariantPullback_invertibleSheaf
    (hc : Sieve.ofArrows _ (fun _ : Unit ↦ p) ∈ Scheme.fpqcTopology Y) :
    (LinearizedInvertibleSheaf.invariantPullback (G := G) p H.w).IsEquivalence :=
  isEquivalence_lift H hc (InvertibleSheaf.isInvertible_le_isQuasicoherent Y)
    (InvertibleSheaf.isInvertible_le_isQuasicoherent X.left)
    (fun M _ h ↦ (SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology
      (fun _ : Unit ↦ p) hc M).mpr fun _ ↦ h) _

end Descent

section Torsor

variable {G : Grp (Over S)} {X : Over S} [ModObj G.X X] {J : GrothendieckTopology Scheme.{u}}

/-- Let `X` be a `G`-torsor over `S` for a topology contained in the fpqc topology. Pullback along
`X ⟶ S` is an equivalence from the quasi-coherent sheaves on `S` to the `G`-linearised
quasi-coherent sheaves on `X`. -/
theorem LinearizedQuasicoherentSheaf.isEquivalence_invariantPullback_of_isTorsor
    (h : (J.over S).IsTorsor G X) (hJ : J ≤ Scheme.fpqcTopology) :
    (LinearizedQuasicoherentSheaf.invariantPullback (G := G.X) X.hom
      ((Over.w _).trans (Over.w _).symm)).IsEquivalence :=
  IsKernelPair.isEquivalence_invariantPullback_quasicoherentSheaf
    ((G.X.isIso_leftSMul_iff_isKernelPair X).1 h.isIso_leftSMul) (hJ S h.ofArrows_hom_mem)

/-- Let `X` be a `G`-torsor over `S` for a topology contained in the fpqc topology. Pullback along
`X ⟶ S` is an equivalence from the finite locally free sheaves on `S` to the `G`-linearised
finite locally free sheaves on `X`. -/
theorem LinearizedFiniteLocallyFreeSheaf.isEquivalence_invariantPullback_of_isTorsor
    (h : (J.over S).IsTorsor G X) (hJ : J ≤ Scheme.fpqcTopology) :
    (LinearizedFiniteLocallyFreeSheaf.invariantPullback (G := G.X) X.hom
      ((Over.w _).trans (Over.w _).symm)).IsEquivalence :=
  IsKernelPair.isEquivalence_invariantPullback_finiteLocallyFreeSheaf
    ((G.X.isIso_leftSMul_iff_isKernelPair X).1 h.isIso_leftSMul) (hJ S h.ofArrows_hom_mem)

/-- Let `X` be a `G`-torsor over `S` for a topology contained in the fpqc topology. Pullback along
`X ⟶ S` is an equivalence from the invertible sheaves on `S` to the `G`-linearised invertible
sheaves on `X`. -/
theorem LinearizedInvertibleSheaf.isEquivalence_invariantPullback_of_isTorsor
    (h : (J.over S).IsTorsor G X) (hJ : J ≤ Scheme.fpqcTopology) :
    (LinearizedInvertibleSheaf.invariantPullback (G := G.X) X.hom
      ((Over.w _).trans (Over.w _).symm)).IsEquivalence :=
  IsKernelPair.isEquivalence_invariantPullback_invertibleSheaf
    ((G.X.isIso_leftSMul_iff_isKernelPair X).1 h.isIso_leftSMul) (hJ S h.ofArrows_hom_mem)

end Torsor

end TauCeti.SchemeAction
