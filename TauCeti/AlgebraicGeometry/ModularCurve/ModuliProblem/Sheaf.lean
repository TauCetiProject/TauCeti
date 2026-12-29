/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Coproduct
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Descent
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover

/-!
# Relatively representable moduli problems are sheaves

Let `𝒫` be a relatively representable moduli problem over `Ell/B`. For an arrow `f : Y ⟶ X` of
`Ell/B`, which exhibits `Y` as the base change of `X` along `f.base`, the `𝒫`-structures on `Y` are
the morphisms from the base of `Y` to the representing scheme `𝒫_X` over the base of `X`
(`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.structureEquiv`). Since schemes are sheaves,
`𝒫` satisfies the sheaf condition for every family of arrows of `Ell/B` whose morphisms of bases
form a covering for a subcanonical topology, for instance the fpqc topology
(`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isSheafFor_ofArrows`). In particular `𝒫`
satisfies fpqc descent
(`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.satisfiesFpqcDescent`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.structureEquiv`: structures on a base change
  of `X` as morphisms to the representing scheme over `X`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isSheafFor_ofArrows`: the sheaf condition for
  a covering family of arrows of `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isSheafFor_cover`: the sheaf condition for the
  base changes of an object of `Ell/B` to the members of an fppf cover of its base.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.satisfiesFpqcDescent`: relatively
  representable moduli problems satisfy fpqc descent.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.2 and 4.7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} (D : P.RelRepData) {X Y Z : EllObj B}

/-- For an arrow `f : Y ⟶ X` of `Ell/B`, the `𝒫`-structures on `Y` correspond to the morphisms over
the base of `X` from the base of `Y` to the scheme `𝒫_X` representing `𝒫` over `X`. -/
noncomputable def structureEquiv (f : Y ⟶ X) : P.obj (op Y) ≃ (Over.mk f.base ⟶ D.rep X) :=
  (P.mapIso (EllObj.isoBaseChange f).symm.op).toEquiv.trans (D.representableBy X).homEquiv.symm

/-- The morphism `D.structureEquiv f a` classifies the structure `a`, transported to the base change
of `X` along `f.base`. -/
theorem homEquiv_structureEquiv (f : Y ⟶ X) (a : P.obj (op Y)) :
    (D.representableBy X).homEquiv (D.structureEquiv f a) =
      P.map (EllObj.isoBaseChange f).inv.op a :=
  (D.representableBy X).homEquiv.apply_symm_apply _

/-- The morphism to the representing scheme corresponding to a structure is natural: pulling back
the structure along `g : Z ⟶ Y` precomposes the morphism with `g.base`. -/
theorem structureEquiv_map {f : Y ⟶ X} (g : Z ⟶ Y) {h : Z ⟶ X} (hg : g ≫ f = h)
    (a : P.obj (op Y)) :
    D.structureEquiv h (P.map g.op a) =
      Over.homMk g.base (by simp [← hg]) ≫ D.structureEquiv f a := by
  subst hg
  let k : Over.mk (g ≫ f).base ⟶ Over.mk f.base := Over.homMk g.base (by simp)
  have hk : (EllObj.isoBaseChange (g ≫ f)).inv ≫ g =
      X.baseChangeFunctor.map k ≫ (EllObj.isoBaseChange f).inv := by
    refine EllObj.hom_ext_of_comp f (by simp) ?_
    have h₁ := EllObj.isoBaseChange_inv_base (g ≫ f)
    have h₂ := EllObj.isoBaseChange_inv_base f
    exact ((congrArg (· ≫ g.base) h₁).trans (Category.id_comp _)).trans
      ((congrArg (g.base ≫ ·) h₂).trans (Category.comp_id _)).symm
  refine (D.representableBy X).homEquiv.injective ?_
  refine (D.homEquiv_structureEquiv _ _).trans (Eq.trans ?_
    (((D.representableBy X).homEquiv_comp k _).trans
      (congrArg _ (D.homEquiv_structureEquiv f a))).symm)
  rw [← Functor.map_comp_apply, ← op_comp, hk, op_comp, Functor.map_comp_apply]
  -- `(P.fibre X).map k.op` is `P.map (X.baseChangeFunctor.map k).op` by definition of `fibre`
  rfl

include D in
/-- **Relatively representable moduli problems are sheaves.** Let `f i : Y i ⟶ X` be a family of
arrows of `Ell/B` whose morphisms of bases generate a covering sieve for a subcanonical topology,
for instance the fpqc topology. A family of `𝒫`-structures on the `Y i` whose pull-backs agree on
every object over two of them comes from a unique `𝒫`-structure on `X`. -/
theorem isSheafFor_ofArrows (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] {ι : Type*}
    {Y : ι → EllObj B} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows (fun i ↦ (Y i).base) (fun i ↦ (f i).base) ∈ J X.base) :
    Presieve.IsSheafFor P (.ofArrows Y f) := by
  have hJ (T : Scheme.{u}) : Presieve.IsSheafFor (yoneda.obj T)
      (.ofArrows (fun i ↦ (Y i).base) fun i ↦ (f i).base) :=
    (Presieve.isSheafFor_iff_generate _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J) _ _ hf)
  have hext {T : Scheme.{u}} {v w : X.base ⟶ T} (h : ∀ i, (f i).base ≫ v = (f i).base ≫ w) :
      v = w :=
    (hJ T).isSeparatedFor.ext (by rintro _ _ ⟨i⟩; exact h i)
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  -- the morphisms to the representing scheme over `X` glue to a section of it
  obtain ⟨v, hv, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 (hJ (D.rep X).left)
    (fun i ↦ (D.structureEquiv (f i) (x i)).left) fun i j Z gi gj hg ↦ by
      obtain ⟨W, e, ki, kj, rfl, rfl, hk⟩ := EllObj.exists_comp_eq_comp (f i) (f j) gi gj hg
      have h := D.structureEquiv_map ki hk (x i)
      rw [hx i j _ ki kj hk, D.structureEquiv_map kj rfl] at h
      simpa using congr(e.hom ≫ $(congrArg CommaMorphism.left h.symm))
  replace hv (i : ι) : (f i).base ≫ v = (D.structureEquiv (f i) (x i)).left := hv i
  have hv' : v ≫ (D.rep X).hom = 𝟙 X.base := hext fun i ↦ by
    rw [reassoc_of% hv i, Over.w]
    exact (Category.comp_id _).symm
  have hs (i : ι) (a : P.obj (op X)) :
      P.map (f i).op a = x i ↔ (f i).base ≫ (D.structureEquiv (𝟙 X) a).left = (f i).base ≫ v := by
    rw [← (D.structureEquiv (f i)).injective.eq_iff,
      D.structureEquiv_map (f i) (Category.comp_id _), Over.OverMorphism.ext_iff, hv,
      Over.comp_left]
    -- `(Over.homMk (f i).base _).left` is `(f i).base` by definition, but `rw` does not match it
    -- with `Over.homMk_left`
    rfl
  refine ⟨(D.structureEquiv (𝟙 X)).symm (Over.homMk v hv'), fun i ↦ (hs i _).2 (by simp),
    fun a ha ↦ (D.structureEquiv (𝟙 X)).injective (Over.OverMorphism.ext (hext fun i ↦ ?_))⟩
  rw [(hs i a).1 (ha i)]
  simp

include D in
/-- A relatively representable moduli problem satisfies the sheaf condition for every single arrow
of `Ell/B` whose morphism of bases is an fpqc cover. -/
theorem isSheafFor_singleton (f : Y ⟶ X) [IsFpqcCover f.base] :
    Presieve.IsSheafFor P (.singleton f) := by
  rw [← Presieve.ofArrows_pUnit.{0}]
  refine D.isSheafFor_ofArrows Scheme.fpqcTopology _ ?_
  rw [Sieve.ofArrows, Presieve.ofArrows_pUnit.{0}]
  exact Precoverage.generate_mem_toGrothendieck
    ((isFpqcCover_iff_singleton_mem_fpqcPrecoverage f.base).1 ‹_›)

include D in
/-- A relatively representable moduli problem satisfies the sheaf condition for the base changes of
an object of `Ell/B` to the members of an fppf cover of its base. -/
theorem isSheafFor_cover (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base) :
    Presieve.IsSheafFor P (.ofArrows _ fun i ↦ X.baseChangeFunctorHom (Over.mk (𝒰.f i))) :=
  D.isSheafFor_ofArrows Scheme.fppfTopology _ <| by
    simp only [EllObj.baseChangeFunctorHom_base]
    -- the base of `X.baseChangeFunctor.obj (Over.mk (𝒰.f i))` is `𝒰.X i` by definition
    exact Precoverage.generate_mem_toGrothendieck 𝒰.mem₀

include D in
/-- A relatively representable moduli problem satisfies fpqc descent. -/
theorem satisfiesFpqcDescent : P.SatisfiesFpqcDescent where
  isSheafFor _ _ f _ _ _ := D.isSheafFor_singleton f

section Sigma

variable {ι : Type u} {Y : ι → EllObj B}

include D in
/-- A family of structures of a relatively representable moduli problem on the members of a family
of objects of `Ell/B` comes from a structure on their coproduct. -/
theorem exists_map_sigmaι_eq (a : ∀ i, P.obj (op (Y i))) :
    ∃ s : P.obj (op (EllObj.sigma Y)), ∀ i, P.map (EllObj.sigmaι Y i).op s = a i := by
  let u (i : ι) := (D.structureEquiv (EllObj.sigmaι Y i) (a i)).left
  have hu (i : ι) : u i ≫ (D.rep (EllObj.sigma Y)).hom = Sigma.ι (fun i ↦ (Y i).base) i :=
    (Over.w (D.structureEquiv (EllObj.sigmaι Y i) (a i))).trans (EllObj.sigmaι_base Y i)
  refine ⟨(D.structureEquiv (𝟙 _)).symm (Over.homMk (Sigma.desc u)
    (Sigma.hom_ext _ _ fun i ↦ by simp [hu])), fun i ↦ ?_⟩
  refine (D.structureEquiv (EllObj.sigmaι Y i)).injective ?_
  rw [D.structureEquiv_map _ (Category.comp_id _), Equiv.apply_symm_apply]
  exact Over.OverMorphism.ext
    ((congrArg (· ≫ Sigma.desc u) (EllObj.sigmaι_base Y i)).trans (Sigma.ι_comp_desc _ _))

include D in
/-- Structures of a relatively representable moduli problem on a coproduct in `Ell/B` are equal if
their restrictions to its members are. -/
theorem sigma_ext {s t : P.obj (op (EllObj.sigma Y))}
    (h : ∀ i, P.map (EllObj.sigmaι Y i).op s = P.map (EllObj.sigmaι Y i).op t) : s = t := by
  refine (D.isSheafFor_ofArrows Scheme.zariskiTopology (EllObj.sigmaι Y) ?_).isSeparatedFor.ext ?_
  · simp only [EllObj.sigmaι_base]
    exact (sigmaOpenCover fun i ↦ (Y i).base).mem_grothendieckTopology
  · rintro _ _ ⟨i⟩
    exact h i

end Sigma

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
