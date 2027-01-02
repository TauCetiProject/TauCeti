/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
public import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Desc
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prod

/-!
# The realization of the diagonal of a bisimplicial set

A bisimplicial set `B`, regarded as a simplicial object in simplicial sets, can be realized in two
ways. One can realize its diagonal `⦋n⦌ ↦ (B _⦋n⦌) _⦋n⦌`. Or one can realize each simplicial set
`B _⦋p⦌` and then the simplicial space `⦋p⦌ ↦ |B _⦋p⦌|`. This file proves that the results are
homeomorphic (`SSet.toTopDiagIso`). The homeomorphism sends the point with barycentric coordinates
`w` of an `n`-simplex `y` of the diagonal to the point `[(y, w), w]` of the iterated realization
(`SSet.toTopDiagIso_hom_toTopObjMk`), and it is natural in `B` (`SSet.toTopDiagIso_hom_naturality`).

The inverse is given on `|B _⦋p⦌| × Δᵖ` by the simplicial map `B _⦋p⦌ ⊗ Δ[p] ⟶ diag B` which sends
`(y, θ)` to `θ^* y`, since realization commutes with the product with `Δ[p]`.

## References

* D. Quillen, *Higher algebraic K-theory I*, Lecture Notes in Mathematics **341** (1973), 85–147,
  Section 1, Lemma on the realization of a bisimplicial space.
* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Chapter IV, Section 1.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology
  Convexity

universe u

namespace SSet

variable (B : SimplicialObject SSet.{u})

/-- The map from the realization of the diagonal to the iterated realization. It sends the point
of an `n`-simplex `y` of the diagonal with coordinates `w` to the point `[(y, w), w]`. -/
private def diagHom : |(SimplicialObject.diag (Type u)).obj B| ⟶
    SimplicialObject.geometricRealization (B ⋙ toTop) :=
  TopCat.ofHom <| toTopDesc (X := (SimplicialObject.diag (Type u)).obj B)
    (fun n y ↦ (SimplicialObject.geometricRealization.ι (B ⋙ toTop) n).comp
      ⟨fun w ↦ (toTopObjMk (X := B _⦋n⦌) y w, ULift.up w),
        (continuous_toTopObjMk _).prodMk continuous_uliftUp⟩)
    fun m n θ y w ↦ by
      refine Eq.trans ?_ (SimplicialObject.geometricRealization.ι_map (B ⋙ toTop) θ
        (toTopObjMk (X := B _⦋n⦌) y (w.map θ)) (ULift.up w))
      refine congrArg (fun z ↦ SimplicialObject.geometricRealization.ι (B ⋙ toTop) m
        (z, ULift.up w)) ?_
      exact (toTopObjMk_map (X := B _⦋m⦌) θ ((B.map θ.op).app _ y) w).trans
        (toTop_map_toTopObjMk (B.map θ.op) y (w.map θ)).symm

private theorem diagHom_toTopObjMk {n : ℕ} (y : ((SimplicialObject.diag (Type u)).obj B) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    diagHom B (toTopObjMk y w) = SimplicialObject.geometricRealization.ι (B ⋙ toTop) n
      (toTopObjMk (X := B _⦋n⦌) y w, ULift.up w) :=
  toTopDesc_toTopObjMk ..

/-- The simplicial map `B_p × Δ[p] ⟶ diag B` which sends `(y, θ)` to `θ^* y`. -/
private def diagAction (p : ℕ) : B _⦋p⦌ ⊗ Δ[p] ⟶ (SimplicialObject.diag (Type u)).obj B where
  app n := ↾fun z ↦ (B.map (stdSimplex.objEquiv z.2).op).app n z.1
  naturality n m f := by
    ext z
    have h : stdSimplex.objEquiv ((Δ[p] : SSet.{u}).map f z.2) =
        f.unop ≫ stdSimplex.objEquiv z.2 := rfl
    have h₁ : B.map (f.unop ≫ stdSimplex.objEquiv z.2).op =
        B.map (stdSimplex.objEquiv z.2).op ≫ B.map f := by
      rw [← B.map_comp]; rfl
    have h₂ := ConcreteCategory.congr_hom
      ((B.map (stdSimplex.objEquiv z.2).op).naturality f) z.1
    refine (congrArg (fun θ ↦ (ConcreteCategory.hom ((B.map (Quiver.Hom.op θ)).app m))
      ((B _⦋p⦌).map f z.1)) h).trans ?_
    refine (congrArg (fun g : B _⦋p⦌ ⟶ B.obj m ↦ (ConcreteCategory.hom (g.app m))
      ((B _⦋p⦌).map f z.1)) h₁).trans ?_
    exact (congrArg (ConcreteCategory.hom ((B.map f).app m)) h₂).trans
      (ConcreteCategory.congr_hom ((B.map f).naturality f) _)

/-- The map `|B_p| × Δᵖ ⟶ |diag B|` given by `diagAction`. -/
private def diagInvApp (p : ℕ) :
    C((B ⋙ toTop) _⦋p⦌ × SimplexCategory.toTop.{u}.obj ⦋p⦌,
      |(SimplicialObject.diag (Type u)).obj B|) :=
  have h : IsHomeomorph (prodComparison toTop (B _⦋p⦌) Δ[p]) :=
    isHomeomorph_prodComparison_toTop _ _ (.inr inferInstance)
  (toTop.map (diagAction B p)).hom.comp
    ((⟨h.homeomorph.symm, h.homeomorph.symm.continuous⟩ :
      C(|B _⦋p⦌| × |Δ[p]|, |B _⦋p⦌ ⊗ Δ[p]|)).comp
      ((ContinuousMap.id _).prodMap
        ⟨fun t ↦ ⦋p⦌.toTopHomeo.symm t.down, by fun_prop⟩))

private theorem diagInvApp_toTopObjMk {p q : ℕ} (y : (B _⦋p⦌) _⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌)
    (w : StdSimplex ℝ (Fin (q + 1))) :
    diagInvApp B p (toTopObjMk y w, ULift.up (w.map θ)) =
      toTopObjMk (X := (SimplicialObject.diag (Type u)).obj B) ((B.map θ.op).app _ y) w := by
  have h : IsHomeomorph (prodComparison toTop (B _⦋p⦌) Δ[p]) :=
    isHomeomorph_prodComparison_toTop _ _ (.inr inferInstance)
  let z : (B _⦋p⦌ ⊗ Δ[p] : SSet.{u}) _⦋q⦌ := (y, stdSimplex.objEquiv.symm θ)
  have hz : h.homeomorph.symm (toTopObjMk y w, ⦋p⦌.toTopHomeo.symm (w.map θ)) =
      toTopObjMk z w := by
    refine (Homeomorph.symm_apply_eq _).2 (Eq.trans ?_ (prodComparison_toTop_toTopObjMk z w).symm)
    refine _root_.Prod.ext rfl ((Homeomorph.symm_apply_eq _).2 ?_)
    exact ((stdSimplex.toTopHomeo_toTopObjMk _ w).trans (by rw [Equiv.apply_symm_apply])).symm
  refine (congrArg (toTop.map (diagAction B p)) hz).trans
    ((toTop_map_toTopObjMk (diagAction B p) z w).trans ?_)
  exact congrArg (fun θ ↦ toTopObjMk (X := (SimplicialObject.diag (Type u)).obj B)
    ((B.map (Quiver.Hom.op θ)).app _ y) w) (stdSimplex.objEquiv.{u}.apply_symm_apply θ)

/-- Every point of `|K| × Δᵖ` is given by a simplex of `K`, a map `θ` to `⦋p⦌` and one system of
coordinates. -/
private theorem exists_toTopObjMk_map (K : SSet.{u}) {p : ℕ} (z : |K|)
    (t : SimplexCategory.toTop.{u}.obj ⦋p⦌) :
    ∃ (q : ℕ) (y : K _⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) (w : StdSimplex ℝ (Fin (q + 1))),
      z = toTopObjMk y w ∧ t = ULift.up (w.map θ) := by
  obtain ⟨c, hc⟩ := prodComparison_toTop_surjective K Δ[p] (z, ⦋p⦌.toTopHomeo.symm t.down)
  obtain ⟨q, x, w, rfl⟩ := exists_toTopObjMk c
  rw [prodComparison_toTop_toTopObjMk] at hc
  refine ⟨q, x.1, stdSimplex.objEquiv x.2, w, (congrArg _root_.Prod.fst hc).symm, ULift.ext ?_⟩
  rw [← stdSimplex.toTopHomeo_toTopObjMk]
  exact ((Homeomorph.symm_apply_eq _).1 (congrArg _root_.Prod.snd hc).symm)

/-- The map from the iterated realization to the realization of the diagonal. -/
private def diagInv : SimplicialObject.geometricRealization (B ⋙ toTop) ⟶
    |(SimplicialObject.diag (Type u)).obj B| :=
  TopCat.ofHom <| SimplicialObject.geometricRealization.desc (diagInvApp B) fun m p f z t ↦ by
    obtain ⟨q, y, θ, w, rfl, rfl⟩ := exists_toTopObjMk_map _ z t
    have h₁ : (B ⋙ toTop).map f.op (toTopObjMk y w) = toTopObjMk ((B.map f.op).app _ y) w :=
      toTop_map_toTopObjMk _ _ _
    have h₂ : SimplexCategory.toTop.{u}.map f (ULift.up (w.map θ)) =
        ULift.up (w.map (θ ≫ f)) :=
      (ULift.ext (SimplexCategory.toTop_map_down f _)).trans
        (congrArg ULift.up (StdSimplex.map_map w θ f))
    have h₃ : (B.map θ.op).app (op ⦋q⦌) ((B.map f.op).app (op ⦋q⦌) y) =
        (B.map (θ ≫ f).op).app (op ⦋q⦌) y := by
      rw [op_comp, B.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact (congrArg (fun z ↦ diagInvApp B m (z, ULift.up (w.map θ))) h₁).trans
      ((diagInvApp_toTopObjMk B _ θ w).trans ((congrArg (fun y ↦ toTopObjMk
        (X := (SimplicialObject.diag (Type u)).obj B) y w) h₃).trans
          ((diagInvApp_toTopObjMk B y (θ ≫ f) w).symm.trans
            (congrArg (fun t ↦ diagInvApp B p (toTopObjMk y w, t)) h₂.symm))))

private theorem diagInv_ι (p : ℕ) (z : |B _⦋p⦌|) (t : SimplexCategory.toTop.{u}.obj ⦋p⦌) :
    diagInv B (SimplicialObject.geometricRealization.ι (B ⋙ toTop) p (z, t)) =
      diagInvApp B p (z, t) :=
  SimplicialObject.geometricRealization.desc_ι ..

/-- **The realization of the diagonal is the iterated realization.** -/
def toTopDiagIso : |(SimplicialObject.diag (Type u)).obj B| ≅
    SimplicialObject.geometricRealization (B ⋙ toTop) where
  hom := diagHom B
  inv := diagInv B
  hom_inv_id := toTop_hom_ext fun n y w ↦ by
    have h : (ULift.up w : SimplexCategory.toTop.{u}.obj ⦋n⦌) = ULift.up (w.map (𝟙 ⦋n⦌)) :=
      congrArg ULift.up (StdSimplex.map_id w).symm
    have h' : (B.map (𝟙 ⦋n⦌).op).app (op ⦋n⦌) y = y := by
      rw [op_id, B.map_id]
      rfl
    rw [ConcreteCategory.comp_apply, TopCat.id_app, diagHom_toTopObjMk]
    refine (diagInv_ι B n _ _).trans ?_
    refine (congrArg (fun t ↦ diagInvApp B n (toTopObjMk (X := B _⦋n⦌) y w, t)) h).trans ?_
    exact (diagInvApp_toTopObjMk B (p := n) y (𝟙 _) w).trans
      (congrArg (fun y ↦ toTopObjMk (X := (SimplicialObject.diag (Type u)).obj B) y w) h')
  inv_hom_id := SimplicialObject.geometricRealization.hom_ext _ fun p z t ↦ by
    obtain ⟨q, y, θ, w, rfl, rfl⟩ := exists_toTopObjMk_map _ z t
    rw [ConcreteCategory.comp_apply, TopCat.id_app]
    refine (congrArg (diagHom B) ((diagInv_ι B p _ _).trans
      (diagInvApp_toTopObjMk B y θ w))).trans ((diagHom_toTopObjMk B _ w).trans ?_)
    refine Eq.trans ?_ ((SimplicialObject.geometricRealization.ι_map (B ⋙ toTop) θ
      (toTopObjMk y w) (ULift.up w)).trans ?_)
    · exact congrArg (fun z ↦ SimplicialObject.geometricRealization.ι (B ⋙ toTop) q
        (z, ULift.up w)) (toTop_map_toTopObjMk (B.map θ.op) y w).symm
    · exact congrArg (fun t ↦ SimplicialObject.geometricRealization.ι (B ⋙ toTop) p
        (toTopObjMk y w, t)) (ULift.ext (SimplexCategory.toTop_map_down θ _))

/-- The isomorphism `toTopDiagIso` sends the point of an `n`-simplex `y` of the diagonal with
coordinates `w` to `[(y, w), w]`. -/
@[simp]
theorem toTopDiagIso_hom_toTopObjMk {n : ℕ} (y : ((SimplicialObject.diag (Type u)).obj B) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopDiagIso B).hom (toTopObjMk y w) = SimplicialObject.geometricRealization.ι (B ⋙ toTop) n
      (toTopObjMk (X := B _⦋n⦌) y w, ULift.up w) :=
  diagHom_toTopObjMk B y w

/-- The isomorphism `toTopDiagIso` is natural in the bisimplicial set. -/
@[reassoc]
theorem toTopDiagIso_hom_naturality {B B' : SimplicialObject SSet.{u}} (φ : B ⟶ B') :
    toTop.map ((SimplicialObject.diag (Type u)).map φ) ≫ (toTopDiagIso B').hom =
      (toTopDiagIso B).hom ≫
        SimplicialObject.geometricRealization.map (Functor.whiskerRight φ toTop) := by
  refine toTop_hom_ext fun n y w ↦ ?_
  refine (congrArg (toTopDiagIso B').hom (toTop_map_toTopObjMk _ y w)).trans
    ((toTopDiagIso_hom_toTopObjMk B' _ w).trans ?_)
  refine Eq.trans ?_ (congrArg (SimplicialObject.geometricRealization.map
    (Functor.whiskerRight φ toTop)) (toTopDiagIso_hom_toTopObjMk B y w)).symm
  refine Eq.trans ?_ (SimplicialObject.geometricRealization.map_ι
    (Functor.whiskerRight φ toTop) n _ _).symm
  exact congrArg (fun z ↦ SimplicialObject.geometricRealization.ι (B' ⋙ toTop) n (z, ULift.up w))
    (toTop_map_toTopObjMk (φ.app (op ⦋n⦌)) y w).symm

end SSet
