/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.NashModification.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor

/-!
# The Nash modification as the closure of a graph

Let `f : X ⟶ S` be a morphism of schemes, `E` a quasi-coherent sheaf on `S`, and `p : f^* E ⟶ F` an
epimorphism of quasi-coherent sheaves on `X`. Let `U` be an open of `X` over which `F` is finite
locally free of constant rank `r`. The restriction of `p` to `U` is a quotient of `(f|_U)^* E`,
so it is classified by a morphism `Φ : U ⟶ G(r, E)` over `S`, the **Gauss map** of `p`
(`AlgebraicGeometry.Scheme.Modules.Hom.nashGaussMap`).

The Nash modification `N(X, F, r, U)` is isomorphic over `X` to the closure of the graph of `Φ`, the
scheme-theoretic image of `(ι, Φ) : U ⟶ X ×_S G(r, E)`
(`AlgebraicGeometry.Scheme.Modules.Hom.nashModificationIsoGraphClosure`), and the isomorphism
carries the quotient of `π_N^* F` classified by `N(X, F, r, U) ⟶ G(r, F)` to the pullback of the
universal quotient of `G(r, E)`
(`AlgebraicGeometry.Scheme.Modules.Hom.nashModificationQuotientIso`). Indeed the closed immersion
`G(r, F) ⟶ X ×_S G(r, E)` induced by `p` carries the morphism `σ_U : U ⟶ G(r, F)` to the graph of
`Φ`, and a closed immersion preserves scheme-theoretic images. No reducedness or finiteness is
needed.

In particular the closure of the graph of `Φ` does not depend on the presentation `p`, up to
isomorphism over `X`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Introduction.
* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §1.4.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {E : S.Modules} [E.IsQuasicoherent]
  {F : X.Modules} [F.IsQuasicoherent] (p : (Modules.pullback f).obj E ⟶ F) [Epi p] (r : ℕ)
  (U : X.Opens)
  (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r)

/-- The **Gauss map** `Φ : U ⟶ G(r, E)` of an epimorphism `p : f^* E ⟶ F`, for an open `U` over
which `F` is finite locally free of constant rank `r`: the morphism classifying the quotient `(U ⟶ X
⟶ S)^* E ≅ (f^* E)|_U ⟶ F|_U`. -/
def nashGaussMap : U.toScheme ⟶ grassmannian E r :=
  have : Epi ((Modules.pullback U.ι).map p) :=
    have : (Modules.pullback U.ι).IsLeftAdjoint := (pullbackPushforwardAdjunction _).isLeftAdjoint
    inferInstance
  grassmannianClassifyingHom (g := U.ι ≫ f) (Q := ⟨_, hF⟩)
    ((Modules.pullbackComp U.ι f).inv.app E ≫ (Modules.pullback U.ι).map p) hr

omit [F.IsQuasicoherent] in
/-- The Gauss map classifies the quotient `(U ⟶ X ⟶ S)^* E ≅ (f^* E)|_U ⟶ F|_U`. -/
theorem nashGaussMap_def [Epi ((Modules.pullback U.ι).map p)] :
    p.nashGaussMap r U hF hr = grassmannianClassifyingHom (g := U.ι ≫ f) (Q := ⟨_, hF⟩)
      ((Modules.pullbackComp U.ι f).inv.app E ≫ (Modules.pullback U.ι).map p) hr :=
  (rfl)

omit [F.IsQuasicoherent] in
/-- The Gauss map lies over the restriction of `f` to `U`. -/
@[reassoc (attr := simp)]
theorem nashGaussMap_toBase :
    p.nashGaussMap r U hF hr ≫ grassmannianToBase E r = U.ι ≫ f :=
  grassmannianClassifyingHom_toBase _ _

omit [E.IsQuasicoherent] [F.IsQuasicoherent] in
/-- For an open `U` of `X`, the restriction to `U` of an epimorphism is an epimorphism. -/
private theorem epi_pullback_map : Epi ((Modules.pullback U.ι).map p) :=
  have : (Modules.pullback U.ι).IsLeftAdjoint := (pullbackPushforwardAdjunction _).isLeftAdjoint
  inferInstance

omit [F.IsQuasicoherent] in
/-- **The Gauss map along a surjection.** Let `φ : E' ⟶ E` be an epimorphism on `S`. The closed
immersion `G(r, E) ⟶ G(r, E')` induced by `φ` carries the Gauss map of `p : f^* E ⟶ F` to the Gauss
map of the composite `f^* E' ⟶ f^* E ⟶ F`. -/
@[reassoc]
theorem nashGaussMap_grassmannianComap {E' : S.Modules} [E'.IsQuasicoherent] (φ : E' ⟶ E) [Epi φ]
    (p' : (Modules.pullback f).obj E' ⟶ F) [Epi p'] (h : (Modules.pullback f).map φ ≫ p = p') :
    p.nashGaussMap r U hF hr ≫ φ.grassmannianComap r = p'.nashGaussMap r U hF hr := by
  subst h
  have := p.epi_pullback_map U
  have := ((Modules.pullback f).map φ ≫ p).epi_pullback_map U
  rw [nashGaussMap, nashGaussMap, grassmannianClassifyingHom_grassmannianComap]
  congr 1
  rw [Functor.map_comp]
  exact NatTrans.naturality_assoc (Modules.pullbackComp U.ι f).inv φ _

/-- The morphism `σ_U : U ⟶ G(r, F)` followed by the morphism `G(r, F) ⟶ G(r, E)` induced by `p` is
the Gauss map of `p`. -/
@[reassoc (attr := simp)]
theorem nashModificationSection_grassmannianToBaseChange :
    nashModificationSection F r U hF hr ≫ p.grassmannianToBaseChange r =
      p.nashGaussMap r U hF hr := by
  rw [← eq_nashModificationSection F r U hF hr
      (grassmannianClassifyingHom (Q := ⟨_, hF⟩) (𝟙 ((Scheme.Modules.pullback U.ι).obj F)) hr)
      (grassmannianClassifyingHom_toBase _ _),
    grassmannianClassifyingHom_grassmannianToBaseChange, nashGaussMap]
  simp only [Category.comp_id]

/-- The closed immersion `G(r, F) ⟶ X ×_S G(r, E)` carries `σ_U` to the graph of the Gauss map. -/
@[reassoc]
theorem nashModificationSection_grassmannianToPullback :
    nashModificationSection F r U hF hr ≫ p.grassmannianToPullback r =
      opensGraph f (grassmannianToBase E r) U (p.nashGaussMap r U hF hr)
        (p.nashGaussMap_toBase r U hF hr) := by
  apply Limits.pullback.hom_ext <;> simp

/-- The Nash modification and the closure of the graph of the Gauss map are the same closed
subscheme of `X ×_S G(r, E)`. -/
theorem ker_nashModificationι_grassmannianToPullback :
    (nashModificationι F r U hF hr ≫ p.grassmannianToPullback r).ker =
      (opensGraph f (grassmannianToBase E r) U (p.nashGaussMap r U hF hr)
        (p.nashGaussMap_toBase r U hF hr)).imageι.ker := by
  rw [Scheme.Hom.ker_imageι_comp, nashModificationSection_grassmannianToPullback,
    Scheme.IdealSheafData.ker_subschemeι]

/-- **The Nash modification is the closure of the graph of the Gauss map.** For an epimorphism `p :
f^* E ⟶ F` with `f : X ⟶ S`, the Nash modification `N(X, F, r, U)` is isomorphic over `X` to the
scheme-theoretic image of the graph `U ⟶ X ×_S G(r, E)` of the Gauss map of `p`. -/
def nashModificationIsoGraphClosure :
    nashModification F r U hF hr ≅
      graphClosure f (grassmannianToBase E r) U (p.nashGaussMap r U hF hr)
        (p.nashGaussMap_toBase r U hF hr) :=
  have h := (p.ker_nashModificationι_grassmannianToPullback r U hF hr).symm
  have := IsClosedImmersion.isIso_lift _ _ h
  asIso (IsClosedImmersion.lift _ _ h.le)

/-- The isomorphism with the graph closure is compatible with the inclusions into
`X ×_S G(r, E)`. -/
@[reassoc (attr := simp)]
theorem nashModificationIsoGraphClosure_hom_imageι :
    (p.nashModificationIsoGraphClosure r U hF hr).hom ≫
        (opensGraph f (grassmannianToBase E r) U (p.nashGaussMap r U hF hr)
          (p.nashGaussMap_toBase r U hF hr)).imageι =
      nashModificationι F r U hF hr ≫ p.grassmannianToPullback r :=
  IsClosedImmersion.lift_fac _ _ _

/-- The isomorphism with the graph closure lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationIsoGraphClosure_hom_graphClosureFst :
    (p.nashModificationIsoGraphClosure r U hF hr).hom ≫ graphClosureFst _ _ _ _ _ =
      nashModificationToBase F r U hF hr := by
  rw [graphClosureFst_def, nashModificationIsoGraphClosure_hom_imageι_assoc,
    grassmannianToPullback_fst, nashModificationι_grassmannianToBase]

/-- Under the isomorphism with the graph closure, the projection of the graph closure to `G(r, E)`
is the inclusion of the Nash modification into `G(r, F)` followed by `G(r, F) ⟶ G(r, E)`. -/
@[reassoc (attr := simp)]
theorem nashModificationIsoGraphClosure_hom_graphClosureSnd :
    (p.nashModificationIsoGraphClosure r U hF hr).hom ≫ graphClosureSnd _ _ _ _ _ =
      nashModificationι F r U hF hr ≫ p.grassmannianToBaseChange r := by
  rw [graphClosureSnd_def, nashModificationIsoGraphClosure_hom_imageι_assoc,
    grassmannianToPullback_snd]

/-- The isomorphism with the graph closure is compatible with the morphisms from `U`. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashModificationIsoGraphClosure_hom :
    toNashModification F r U hF hr ≫ (p.nashModificationIsoGraphClosure r U hF hr).hom =
      toGraphClosure _ _ _ _ _ := by
  rw [← cancel_mono (opensGraph f (grassmannianToBase E r) U (p.nashGaussMap r U hF hr)
    (p.nashGaussMap_toBase r U hF hr)).imageι, Category.assoc,
    nashModificationIsoGraphClosure_hom_imageι, Scheme.Hom.toImage_imageι_assoc,
    Scheme.Hom.toImage_imageι, nashModificationSection_grassmannianToPullback]

/-- The morphism from the Nash modification to `G(r, E)` through the graph closure lies over
`N(X, F, r, U) ⟶ X ⟶ S`. -/
theorem nashModificationIsoGraphClosure_hom_graphClosureSnd_toBase :
    ((p.nashModificationIsoGraphClosure r U hF hr).hom ≫ graphClosureSnd _ _ _ _ _) ≫
        grassmannianToBase E r = nashModificationToBase F r U hF hr ≫ f := by
  simp

/-- **The universal quotient on the Nash modification.** The pullback of the universal quotient of
`G(r, E)` along `N(X, F, r, U) ≅ graph closure ⟶ G(r, E)` is the quotient of `π_N^* F` classified by
the inclusion of the Nash modification into `G(r, F)`, compatibly with the projections
(`nashModificationQuotientIso_hom`). -/
def nashModificationQuotientIso :
    (Modules.pullback ((p.nashModificationIsoGraphClosure r U hF hr).hom ≫
        graphClosureSnd _ _ _ _ _)).obj (grassmannianUniversalQuotient E r).obj ≅
      ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotient
        (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)).obj :=
  (Scheme.Hom.grassmannianUniversalQuotientPullbackIso _
      (p.nashModificationIsoGraphClosure_hom_graphClosureSnd_toBase r U hF hr)).symm ≪≫
    grassmannianClassifiedQuotientIsoOfEq
      ((Modules.pullbackComp _ f).inv.app E ≫ (Modules.pullback _).map p ≫
        (nashModificationToBase F r U hF hr).grassmannianClassifiedQuotientπ _
          (nashModificationι_grassmannianToBase F r U hF hr))
      (Scheme.Hom.rank_grassmannianClassifiedQuotient _ _ _) _ _
      (by rw [← grassmannianClassifyingHom_grassmannianToBaseChange,
        grassmannianClassifyingHom_grassmannianClassifiedQuotientπ,
        nashModificationIsoGraphClosure_hom_graphClosureSnd])

/-- Under `nashModificationQuotientIso`, the pullback of the universal projection of `G(r, E)` is
the composite of the pullback of `p` with the projection from `π_N^* F`. -/
@[reassoc]
theorem nashModificationQuotientIso_hom :
    (Modules.pullbackCongr
          (p.nashModificationIsoGraphClosure_hom_graphClosureSnd_toBase r U hF hr).symm).hom.app E ≫
        (Modules.pullbackComp ((p.nashModificationIsoGraphClosure r U hF hr).hom ≫
          graphClosureSnd _ _ _ _ _) (grassmannianToBase E r)).inv.app E ≫
        (Modules.pullback ((p.nashModificationIsoGraphClosure r U hF hr).hom ≫
          graphClosureSnd _ _ _ _ _)).map (grassmannianUniversalQuotientπ E r) ≫
        (p.nashModificationQuotientIso r U hF hr).hom =
      (Modules.pullbackComp (nashModificationToBase F r U hF hr) f).inv.app E ≫
        (Modules.pullback (nashModificationToBase F r U hF hr)).map p ≫
        (nashModificationToBase F r U hF hr).grassmannianClassifiedQuotientπ
          (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr) := by
  have h := Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom
    _ (p.nashModificationIsoGraphClosure_hom_graphClosureSnd_toBase r U hF hr)
  rw [nashModificationQuotientIso, Iso.trans_hom, Iso.symm_hom, ← reassoc_of% h,
    Iso.hom_inv_id_assoc]
  exact grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom _ _ _ _ _

end AlgebraicGeometry.Scheme.Modules.Hom
