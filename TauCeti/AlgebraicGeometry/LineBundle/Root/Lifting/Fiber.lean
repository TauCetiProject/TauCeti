/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Over
public import TauCeti.AlgebraicGeometry.LineBundle.Root.Automorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Root.Pullback
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Fiber

/-!
# Roots of a line bundle and lifts of its frame torsor

Let `L` be an invertible sheaf on a scheme `X`, `n` a natural number, and `J` a topology on schemes
between the Zariski and the fpqc topology. An `n`-th root of `L` is an invertible sheaf `M` with an
isomorphism `φ : M^{⊗n} ≅ L` (`TauCeti.AlgebraicGeometry.LineBundle.Root`). A lift of the frame
torsor of `L` along the `n`-th power of `𝔾_m` is a `𝔾_m`-torsor `Q` with an isomorphism from its
extension along the `n`-th power to the frame torsor of `L`
(`CategoryTheory.Sheaf.Torsor.LiftingFiber`).

Taking frames is an equivalence from invertible sheaves to `𝔾_m`-torsors under which the `n`-th
tensor power corresponds to extension along the `n`-th power
(`AlgebraicGeometry.Scheme.Modules.frameTorsorCompPowIso`). Hence it induces an equivalence
`toLiftingFiber` from the groupoid of roots of `L` to the groupoid of lifts of the frame torsor of
`L`. It sends `(M, φ)` to the frame torsor of `M`, with the isomorphism that sends a frame `p` of
`M` to the frame `φ ∘ p^{⊗n}` of `L`.

For an `X`-scheme `T` there is the same equivalence `toLiftingFiberOver` between the roots of the
pullback of `L` to `T.left` and the lifts of the restriction of the frame torsor of `L` to the slice
at `T` of the big site of `X`. These equivalences are compatible with restriction along a morphism
`T' ⟶ T` over `X`; `TauCeti.AlgebraicGeometry.LineBundle.Root.Lifting.Pseudofunctor` assembles them
into an equivalence of pseudofunctors.

The automorphism of a root given by an `n`-th root of unity `ζ`, multiplication by `ζ` on `M`,
composes every frame with `ζ`. As `𝔾_m` acts on frames by `g • p = p ∘ g⁻¹`, it goes to the
translation by `ζ⁻¹` (`toLiftingFiber_map_rootsOfUnityMulEquivAut_hom_app`). This sign enters the
comparison of the bands of the two gerbes.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundle.Root.toLiftingFiber`: the equivalence from the roots of `L`
  to the lifts of its frame torsor.
* `TauCeti.AlgebraicGeometry.LineBundle.Root.toLiftingFiberOver`: the same equivalence over an
  `X`-scheme `T`, with values in the lifts on the slice at `T`.
* `Root.toLiftingFiber_map_rootsOfUnityMulEquivAut_hom_app` and
  `Root.toLiftingFiberOver_map_rootsOfUnityMulEquivAut_hom_app`, in the same namespace: their
  values on the automorphisms given by roots of unity.
* `TauCeti.AlgebraicGeometry.LineBundle.Root.toLiftingFiberOver_obj_restriction_obj_hom`: the
  compatibility of `toLiftingFiberOver` with restriction.

## References

* J. Giraud, *Cohomologie non abélienne*, Chapitre IV, §2.5, for the lifts of a torsor.
* E. Andreini, Y. Jiang, H.-H. Tseng, *Gromov–Witten theory of root gerbes I*, arXiv:0907.2087,
  §2.2, for the gerbe of roots of a line bundle.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules CategoryTheory.Sheaf

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

universe u

variable {X : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)
  (hZ : zariskiTopology ≤ J)

/-- Multiplication by a global unit `u` on a module `M` acts on the frames of `M` over `T` as the
inverse of the restriction of `u` to `T`. -/
private lemma frameMapOfIso_eq_smul {M : X.Modules} [M.IsQuasicoherent] (ι : M ≅ M) (u : Γ(X, ⊤)ˣ)
    (hι : ι.hom = globalSectionsSmul M (u : Γ(X, ⊤))) (T : Over X)
    (p : (frameSheaf M hJ).obj.obj (op T)) :
    frameMapOfIso ι T p =
      GmGrpObjEquiv (hJ := hJ) T (Units.map T.hom.appTop.hom u)⁻¹ • p := by
  apply (frameSheafObjEquiv M T).injective
  rw [frameSheafObjEquiv_frameMapOfIso, frameSheafObjEquiv_GmGrpObjEquiv_smul]
  ext1
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, inv_inv, hι]
  refine (congrArg (_ ≫ ·) (pullback_map_globalSectionsSmul T.hom _ _)).trans ?_
  exact (globalSectionsSmul_naturality _ _).symm

/-! ### Roots and lifts on the big site of `X` -/

section Fiber

variable [HasWeakSheafify (J.over X) (Type u)] [(J.over X).WEqualsLocallyBijective (Type u)]

/-- **Roots of `L` are lifts of the frame torsor of `L`.** The functor sends a root
`(M, φ : M^{⊗n} ≅ L)` to the frame torsor of `M`, with the comparison `frameTorsorPowIso` of its
extension along the `n`-th power with the frame torsor of `M^{⊗n}`, followed by the map of frame
torsors induced by `φ`. It is an equivalence (`isEquivalence_toLiftingFiber`). -/
-- The body is exposed so that the torsor of the image of a root is the frame torsor by definition,
-- which the statements about its sections use.
@[expose] def toLiftingFiber (L : InvertibleSheaf X) (n : ℕ) :
    Root L n ⥤ Torsor.LiftingFiber (gmGrpPowHom hJ n) (frameTorsor L.obj hJ hZ) :=
  CostructuredArrow.map₂ (F := frameTorsorFunctor hJ hZ) (G := frameTorsorFunctor hJ hZ)
    (frameTorsorCompPowIso hJ hZ n).hom (𝟙 _)

/-- The functor from the roots of `L` to the lifts of its frame torsor is an equivalence. -/
instance isEquivalence_toLiftingFiber (L : InvertibleSheaf X) (n : ℕ) :
    (toLiftingFiber hJ hZ L n).IsEquivalence :=
  -- The target of this identity is `frameTorsor L.obj hJ hZ` only by definition.
  have : IsIso (Y := frameTorsor L.obj hJ hZ) (𝟙 ((frameTorsorFunctor hJ hZ).obj (Core.mk L))) :=
    IsIso.id _
  CostructuredArrow.isEquivalenceMap₂ (F := frameTorsorFunctor hJ hZ)
    (G := frameTorsorFunctor hJ hZ) (frameTorsorCompPowIso hJ hZ n).hom (𝟙 _)

variable {L : InvertibleSheaf X} {n : ℕ}

/-- The torsor of the lift given by a root is the frame torsor of its line bundle. -/
@[simp]
lemma toLiftingFiber_obj_left (R : Root L n) :
    ((toLiftingFiber hJ hZ L n).obj R).left = frameTorsor R.lineBundle.obj hJ hZ :=
  (rfl)

/-- The structure isomorphism of the lift given by a root `(M, φ)` is `frameTorsorPowIso` followed
by the map of frame torsors induced by `φ`. -/
lemma toLiftingFiber_obj_hom (R : Root L n) :
    ((toLiftingFiber hJ hZ L n).obj R).hom =
      (frameTorsorPowIso hJ hZ R.lineBundle n).hom ≫ (frameTorsorFunctor hJ hZ).map R.hom :=
  (CostructuredArrow.map₂_obj_hom (F := frameTorsorFunctor hJ hZ) (G := frameTorsorFunctor hJ hZ)
    (frameTorsorCompPowIso hJ hZ n).hom (𝟙 _) R).trans
      (congrArg₂ (· ≫ ·) (frameTorsorCompPowIso_hom_app hJ hZ n R.left) (Category.comp_id _))

/-- The structure isomorphism of the lift given by a root `(M, φ)` sends the image of a frame `p` of
`M` to the frame `φ ∘ p^{⊗n}` of `L`. -/
@[simp]
lemma toLiftingFiber_obj_hom_hom_hom_app_toMap (R : Root L n) (T : Over X)
    (p : (frameSheaf R.lineBundle.obj hJ).obj.obj (op T)) :
    ((toLiftingFiber hJ hZ L n).obj R).hom.hom.hom.app (op T)
        (((frameTorsor R.lineBundle.obj hJ hZ).toMap (gmGrpPowHom hJ n)).hom.app (op T) p) =
      frameMapOfIso (M := (tensorPow R.lineBundle n).obj) (N := L.obj)
        ((SheafOfModules.isInvertible X).ι.mapIso R.powerIso) T
          (framePow R.lineBundle (op T) p n) := by
  rw [toLiftingFiber_obj_hom]
  refine (congrArg (((frameTorsorFunctor hJ hZ).map R.hom).hom.hom.app (op T))
    (frameTorsorPowIso_hom_hom_hom_app_toMap hJ hZ R.lineBundle n (op T) p)).trans ?_
  exact frameTorsorFunctor_map_hom_app hJ hZ R.hom (op T) _

/-- The morphism of torsors given by an arrow of roots is the map of frame torsors induced by the
underlying isomorphism of line bundles. -/
@[simp]
lemma toLiftingFiber_map_left {R S : Root L n} (f : R ⟶ S) :
    ((toLiftingFiber hJ hZ L n).map f).left = (frameTorsorFunctor hJ hZ).map f.left :=
  (rfl)

/-- The automorphism of a root given by an `n`-th root of unity `ζ`, multiplication by `ζ` on the
line bundle, goes to the automorphism of the lift that composes every frame with `ζ`. As `𝔾_m` acts
on frames by `g • p = p ∘ g⁻¹`, this is the translation by `ζ⁻¹`. -/
lemma toLiftingFiber_map_rootsOfUnityMulEquivAut_hom_app (R : Root L n)
    (ζ : rootsOfUnity n Γ(X, ⊤)) (T : Over X)
    (p : (frameSheaf R.lineBundle.obj hJ).obj.obj (op T)) :
    ((toLiftingFiber hJ hZ L n).map (R.rootsOfUnityMulEquivAut ζ).asIso.hom).left.hom.hom.app
        (op T) p =
      HSMul.hSMul (α := (GmGrp X J hJ).obj.obj (op T))
        (GmGrpObjEquiv (hJ := hJ) T (Units.map T.hom.appTop.hom (ζ : Γ(X, ⊤)ˣ))⁻¹) p :=
  (frameTorsorFunctor_map_hom_app hJ hZ _ (op T) p).trans
    (frameMapOfIso_eq_smul hJ _ _ (rootsOfUnityMulEquivAut_apply_hom R ζ) T p)

end Fiber

/-! ### Roots and lifts over an `X`-scheme -/

section Over

variable (T : Over X) [HasWeakSheafify ((J.over X).over T) (Type u)]
  [((J.over X).over T).WEqualsLocallyBijective (Type u)]

/-- **Roots over `T` are lifts on the slice at `T`.** For an `X`-scheme `T`, the functor sends a
root `(M, φ)` of the pullback of `L` to `T.left` to the frame torsor of `M`, as a torsor on the
slice at `T` of the big site of `X`, with the isomorphism from its extension along the `n`-th power
to the restriction of the frame torsor of `L` induced by `φ`. It is an equivalence
(`isEquivalence_toLiftingFiberOver`). -/
-- The body is exposed so that the torsor of the image of a root is `frameTorsorOver` by definition,
-- which the comparison of the pseudofunctors of roots and of lifts uses.
@[expose] def toLiftingFiberOver (L : InvertibleSheaf X) (n : ℕ) :
    Root ((InvertibleSheaf.pullback T.hom).obj L) n ⥤
      Torsor.LiftingFiber (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n))
        ((frameTorsor L.obj hJ hZ).restrict ((J.over X).over T) (Over.forget T)) :=
  CostructuredArrow.map₂ (F := frameTorsorOver hJ hZ T) (G := frameTorsorOver hJ hZ T)
    (frameTorsorOverCompPowIso hJ hZ T n).hom (frameTorsorOverIso hJ hZ T L).hom

/-- The functor from the roots over `T` to the lifts on the slice at `T` is an equivalence. -/
instance isEquivalence_toLiftingFiberOver (L : InvertibleSheaf X) (n : ℕ) :
    (toLiftingFiberOver hJ hZ T L n).IsEquivalence :=
  CostructuredArrow.isEquivalenceMap₂ _ _

variable {L : InvertibleSheaf X} {n : ℕ}

/-- The torsor of the lift given by a root over `T` is the frame torsor of its line bundle. -/
@[simp]
lemma toLiftingFiberOver_obj_left (R : Root ((InvertibleSheaf.pullback T.hom).obj L) n) :
    ((toLiftingFiberOver hJ hZ T L n).obj R).left = (frameTorsorOver hJ hZ T).obj R.left :=
  (rfl)

/-- The structure isomorphism of the lift given by a root `(M, φ)` over `T` is
`frameTorsorOverPowIso`, followed by the map of frame torsors induced by `φ` and by the comparison
`frameTorsorOverIso` with the restriction of the frame torsor of `L`. -/
lemma toLiftingFiberOver_obj_hom (R : Root ((InvertibleSheaf.pullback T.hom).obj L) n) :
    ((toLiftingFiberOver hJ hZ T L n).obj R).hom =
      (frameTorsorOverPowIso hJ hZ T R.lineBundle n).hom ≫ (frameTorsorOver hJ hZ T).map R.hom ≫
        (frameTorsorOverIso hJ hZ T L).hom :=
  (CostructuredArrow.map₂_obj_hom (F := frameTorsorOver hJ hZ T) (G := frameTorsorOver hJ hZ T)
    (frameTorsorOverCompPowIso hJ hZ T n).hom (frameTorsorOverIso hJ hZ T L).hom R).trans
      (congrArg (· ≫ _) (frameTorsorOverCompPowIso_hom_app hJ hZ T n R.left))

/-- The morphism of torsors given by an arrow of roots over `T` is the map of frame torsors induced
by the underlying isomorphism of line bundles. -/
@[simp]
lemma toLiftingFiberOver_map_left {R S : Root ((InvertibleSheaf.pullback T.hom).obj L) n}
    (f : R ⟶ S) :
    ((toLiftingFiberOver hJ hZ T L n).map f).left = (frameTorsorOver hJ hZ T).map f.left :=
  (rfl)

/-- The automorphism of a root over `T` given by an `n`-th root of unity `ζ` on `T.left` goes to the
translation by `ζ⁻¹`, as in `toLiftingFiber_map_rootsOfUnityMulEquivAut_hom_app`. -/
lemma toLiftingFiberOver_map_rootsOfUnityMulEquivAut_hom_app
    (R : Root ((InvertibleSheaf.pullback T.hom).obj L) n) (ζ : rootsOfUnity n Γ(T.left, ⊤))
    (W : Over T) (p : (frameSheaf R.lineBundle.obj hJ).obj.obj (op (Over.mk W.hom.left))) :
    ((toLiftingFiberOver hJ hZ T L n).map (R.rootsOfUnityMulEquivAut ζ).asIso.hom).left.hom.hom.app
        (op W) (frameTorsorOverObjEquiv hJ hZ T R.left W p) =
      HSMul.hSMul (α := ((GmGrp X J hJ).over T).obj.obj (op W))
        (GmGrpObjEquiv (hJ := hJ) W.left (Units.map W.hom.left.appTop.hom (ζ : Γ(T.left, ⊤)ˣ))⁻¹)
          (frameTorsorOverObjEquiv hJ hZ T R.left W p) :=
  (frameTorsorOver_map_hom_app T _ W p).trans
    ((congrArg (frameTorsorOverObjEquiv hJ hZ T R.left W) (frameMapOfIso_eq_smul hJ _ _
      (rootsOfUnityMulEquivAut_apply_hom R ζ) (Over.mk W.hom.left) p)).trans
        (frameTorsorOverObjEquiv_smul T R.left W _ p).symm)

/-- Pasting of three commutative squares, whose edges are images under the functors `F` and `G`. -/
private lemma comp_map_comp_of_squares {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : E ⥤ D) {x y z w : C} {c₁ : x ⟶ y} {c₂ : y ⟶ z} {c₃ : z ⟶ w}
    {a b c d : E} {p : a ⟶ b} {r : b ⟶ c} {o : c ⟶ d} {P Q : D} {α : P ⟶ Q} {β : Q ⟶ G.obj a}
    {p' : P ⟶ F.obj x} {ρ : F.obj y ⟶ G.obj b} {ρ' : F.obj z ⟶ G.obj c} {σ : F.obj w ⟶ G.obj d}
    (h₁ : α ≫ β ≫ G.map p = p' ≫ F.map c₁ ≫ ρ) (h₂ : F.map c₂ ≫ ρ' = ρ ≫ G.map r)
    (h₃ : ρ' ≫ G.map o = F.map c₃ ≫ σ) :
    α ≫ β ≫ G.map (p ≫ r ≫ o) = p' ≫ F.map (c₁ ≫ c₂ ≫ c₃) ≫ σ := by
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h₁, ← reassoc_of% h₂, h₃]

variable {T} in
/-- **The lifts of roots are compatible with restriction.** Along `a : T' ⟶ T` over `X`, the
comparison `frameTorsorOverRestrictIso` of the frame torsor of `a^* M` with the restriction of the
frame torsor of `M` identifies the structure isomorphism of the lift given by the restriction of a
root `(M, φ)` with the restriction of the structure isomorphism of the lift given by `(M, φ)`. -/
lemma toLiftingFiberOver_obj_restriction_obj_hom
    {T' : Over X} [HasWeakSheafify ((J.over X).over T') (Type u)]
    [((J.over X).over T').WEqualsLocallyBijective (Type u)] (a : T' ⟶ T)
    (R : Root ((InvertibleSheaf.pullback T.hom).obj L) n) :
    ((toLiftingFiberOver hJ hZ T' L n).obj ((restriction (Over.w a) L n).obj R)).hom =
      (Torsor.mapFunctor (((J.over X).overPullback GrpCat.{u} T').map (gmGrpPowHom hJ n))).map
          (frameTorsorOverRestrictIso hJ hZ a R.left).hom ≫
        (((frameTorsorOver hJ hZ T).obj R.left).mapRestrictCanonicalIso (Over.map a)
          (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n))).hom ≫
        (Torsor.overMapPullback a).map ((toLiftingFiberOver hJ hZ T L n).obj R).hom := by
  have hR : ((restriction (Over.w a) L n).obj R).hom =
      (Core.isoMk ((InvertibleSheaf.pullback a.left).mapTensorPowIso R.lineBundle n).symm).hom ≫
        (InvertibleSheaf.pullback a.left).core.map R.hom ≫
          (Core.isoMk ((InvertibleSheaf.pullbackCompIsoOfEq (Over.w a)).app L)).hom := by
    apply CoreHom.ext
    refine (mapIso_powerIso _ n _).trans ?_
    rw [pullback_obj_powerIso]
    exact Iso.trans_assoc _ _ _
  rw [toLiftingFiberOver_obj_hom, toLiftingFiberOver_obj_hom, hR]
  exact (comp_map_comp_of_squares (frameTorsorOver hJ hZ T') (Torsor.overMapPullback a)
    (mapFunctor_map_frameTorsorOverRestrictIso_hom_comp hJ hZ a R.lineBundle n)
    (frameTorsorOverRestrictIso_hom_naturality hJ hZ a R.hom)
    (frameTorsorOverRestrictIso_hom_comp_overMapPullback_map hJ hZ a L)).symm

end Over

end TauCeti.AlgebraicGeometry.LineBundle.Root
