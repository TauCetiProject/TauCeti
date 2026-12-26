/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.IsoClasses
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Quotient
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Sites.Big.Representability

/-!
# Rigid, relatively representable, affine moduli problems are representable

This file proves Katz and Mazur's Theorem 4.7.0: a moduli problem `𝒫` over `Ell/B` which is
relatively representable, affine over `Ell/B` and rigid is represented by an elliptic curve over a
scheme affine over `B`
(`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.exists_isAffineHom_representableBy`). The base `B`
is an arbitrary scheme.

By rigidity it suffices to represent the presheaf `𝒫.isoClasses` of isomorphism classes of
elliptic curves with a `𝒫`-structure, which is an fpqc sheaf on `B`-schemes
(`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.isSheaf_isoClasses`).

1. **With a rigidifier.** Let `δ` be a relatively representable problem, finite, flat, locally of
   finite presentation and surjective over `Ell/B`, and suppose that `(𝒫, δ)` is represented by an
   object `V` of `Ell/B` with affine base. The universal `𝒫`-structure on `V` gives an element of
   `𝒫.isoClasses(V.base)` with equal pull-backs to the scheme of two rigidifications, so it descends
   to the quotient `𝕄(𝒫, δ) / 𝕄(𝒫, δ, δ)`, which therefore represents `𝒫.isoClasses`: the inverse
   bijection is the classifying morphism
   `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.toDoubleQuotient`.
2. **Locally on `B`.** Where an integer `N ≥ 4` is invertible, the naive problem `[Γ₁(N)]` is such a
   rigidifier: it is finite étale and surjective over `Ell`, and represented by `Y₁(N)`, which is
   affine over `B`. Every point of `B` has residue characteristic different from `2` or from `3`, so
   it has a neighbourhood on which `4` or `9` is invertible.
3. **Gluing.** Representability of a Zariski sheaf on `B`-schemes is local on `B`.

Katz and Mazur use the Legendre problem over `ℤ[1/2]` and full level three over `ℤ[1/3]` as
rigidifiers. The problems `[Γ₁(4)]` and `[Γ₁(9)]` serve the same purpose: the quotient by the scheme
of two rigidifications does not need a group acting on the rigidifier.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.exists_isRepresentedBy_doubleQuotient`:
  for a rigid problem `𝒫` and a rigidifier `δ`, the quotient `𝕄(𝒫, δ) / 𝕄(𝒫, δ, δ)` represents the
  isomorphism classes of `𝒫`-structures, with classifying morphisms `toDoubleQuotient`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.exists_isAffineHom_representableBy`: a rigid,
  relatively representable, affine moduli problem is represented by an elliptic curve over a scheme
  affine over the base.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Theorem 4.7.0 and Appendix A.4.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P Q : ModuliProblem B}

/-! ### The quotient of a rigidified moduli scheme represents the isomorphism classes -/

namespace RelRepData

section Quotient

variable (D : Q.RelRepData) {V : EllObj B} (R : (P ⊗ Q).RepresentableBy V)
  (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
  (hs : D.HasProperty @Surjective) (DP : P.RelRepData) (hP : P.IsRigid)
  [IsAffine V.base] [IsFinite (D.rep V).hom] [Flat (D.rep V).hom]
  [LocallyOfFinitePresentation (D.rep V).hom]

/-- The projection `𝕄(𝒫, δ) ⟶ 𝕄(𝒫, δ) / 𝕄(𝒫, δ, δ)`, as a morphism of `B`-schemes. -/
private noncomputable def overDoubleQuotientπ :
    (EllObj.forget B).obj V ⟶ Over.mk (D.doubleQuotientStructureMap R hP) :=
  Over.homMk (D.doubleQuotientπ R) (D.doubleQuotientπ_doubleQuotientStructureMap R hP)

private instance isFpqcCover_overDoubleQuotientπ_left :
    IsFpqcCover (D.overDoubleQuotientπ R hP).left :=
  have := D.isFinite_doubleQuotientπ R hP
  have := D.flat_doubleQuotientπ R hP
  have := D.surjective_doubleQuotientπ R hP
  have : QuasiCompact (D.doubleQuotientπ R) := inferInstance
  IsFpqcCover.of_quasiCompact (D.doubleQuotientπ R)

include DP in
/-- The class of the universal `𝒫`-structure on `V` descends to the quotient. -/
private theorem exists_map_overDoubleQuotientπ_eq :
    ∃ m : P.isoClasses.obj (op (Over.mk (D.doubleQuotientStructureMap R hP))),
      P.isoClasses.map (D.overDoubleQuotientπ R hP).op m = isoClass (R.homEquiv (𝟙 V)).1 := by
  obtain ⟨m, hm, -⟩ := Presieve.isSheafFor_singleton.1
    (hP.isSheafFor_isoClasses_singleton DP (D.overDoubleQuotientπ R hP))
    (isoClass (R.homEquiv (𝟙 V)).1) fun g₁ g₂ hg ↦ by
      -- the pull-backs of `V` along `g₁` and `g₂` are isomorphic, compatibly with `𝒫`-structures
      let f := V.baseChangeHom g₁
      have hb : f.base ≫ D.doubleQuotientπ R =
          g₂.left ≫ (𝟙 V : V ⟶ V).base ≫ D.doubleQuotientπ R := by
        rw [EllObj.baseChangeHom_base, EllObj.id_base]
        exact (congrArg CommaMorphism.left hg).trans
          (congrArg (g₂.left ≫ ·) (Category.id_comp (D.doubleQuotientπ R)).symm)
      obtain ⟨σ, hσ, h⟩ := (D.base_comp_doubleQuotientπ_eq_iff R hP f (𝟙 V) g₂.left).1 hb
      rw [isoClasses_map_isoClass_baseChange]
      exact ((isoClasses_map_isoClass_eq_iff (X := V.baseChange g₁) _ _ g₂).2
        ⟨σ, hσ, h.trans (map_fst_homEquiv_id R f).symm⟩).symm
  exact ⟨m, hm⟩

/-- The classifying morphism of a `𝒫`-structure, as a morphism of `B`-schemes. -/
private noncomputable def overToDoubleQuotient {X : EllObj B} (a : P.obj (op X)) :
    (EllObj.forget B).obj X ⟶ Over.mk (D.doubleQuotientStructureMap R hP) :=
  Over.homMk (D.toDoubleQuotient R hf hl hs a)
    (D.toDoubleQuotient_doubleQuotientStructureMap R hf hl hs hP a)

include DP in
/-- The class of a `𝒫`-structure is the pull-back of the descended class along its classifying
morphism. -/
private theorem map_overToDoubleQuotient
    {m : P.isoClasses.obj (op (Over.mk (D.doubleQuotientStructureMap R hP)))}
    (hm : P.isoClasses.map (D.overDoubleQuotientπ R hP).op m = isoClass (R.homEquiv (𝟙 V)).1)
    {X : EllObj B} (a : P.obj (op X)) :
    P.isoClasses.map (D.overToDoubleQuotient R hf hl hs hP a).op m = isoClass a := by
  -- compare the two sides over the scheme of `δ`-structures on `X`, where `a` is classified by an
  -- arrow `k` to `V`
  let r := X.baseChangeFunctorHom (D.rep X)
  let k := D.rigidification R a
  have hk : P.map k.op (R.homEquiv (𝟙 V)).1 = P.map r.op a := by
    rw [map_fst_homEquiv_id, homEquiv_rigidification]
  have hkr : (EllObj.forget B).map r ≫ D.overToDoubleQuotient R hf hl hs hP a =
      (EllObj.forget B).map k ≫ D.overDoubleQuotientπ R hP := by
    have h := D.comp_toDoubleQuotient R hf hl hs a r (D.universal X)
    rw [← homEquiv_rigidification, Equiv.symm_apply_apply] at h
    exact Over.OverMorphism.ext h
  have : IsFpqcCover ((EllObj.forget B).map r).left := by
    have hr : r.base = (D.rep X).hom := EllObj.baseChangeFunctorHom_base _
    have : Flat r.base := by rw [hr]; exact D.hasProperty_iff.1 hf X
    have : LocallyOfFinitePresentation r.base := by rw [hr]; exact D.hasProperty_iff.1 hl X
    have : Surjective r.base := by rw [hr]; exact D.hasProperty_iff.1 hs X
    exact inferInstanceAs (IsFpqcCover r.base)
  refine (hP.isSheafFor_isoClasses_singleton DP ((EllObj.forget B).map r)).isSeparatedFor.ext ?_
  rintro _ _ ⟨⟩
  rw [← Functor.map_comp_apply, ← op_comp, hkr, op_comp, Functor.map_comp_apply, hm,
    isoClasses_map_isoClass, isoClasses_map_isoClass, hk]

/-- A morphism to the quotient which pulls the descended class back to the class of a `𝒫`-structure
is the classifying morphism of that structure. -/
private theorem eq_overToDoubleQuotient
    {m : P.isoClasses.obj (op (Over.mk (D.doubleQuotientStructureMap R hP)))}
    (hm : P.isoClasses.map (D.overDoubleQuotientπ R hP).op m = isoClass (R.homEquiv (𝟙 V)).1)
    {X : EllObj B} {a : P.obj (op X)}
    {k : (EllObj.forget B).obj X ⟶ Over.mk (D.doubleQuotientStructureMap R hP)}
    (hk : P.isoClasses.map k.op m = isoClass a) : k = D.overToDoubleQuotient R hf hl hs hP a := by
  -- compare the two sides over the base change `Z` of `V.base` along `k`
  let c := D.overDoubleQuotientπ R hP
  let Z : Over B := Over.mk (pullback.fst k.left c.left ≫ ((EllObj.forget B).obj X).hom)
  let u : Z ⟶ (EllObj.forget B).obj X := Over.homMk (pullback.fst k.left c.left)
  let v : Z ⟶ (EllObj.forget B).obj V := Over.homMk (pullback.snd k.left c.left) (by
    rw [← Over.w c, ← pullback.condition_assoc, Over.w k]
    exact (Over.mk_hom _).symm)
  have huv : u ≫ k = v ≫ c := Over.OverMorphism.ext pullback.condition
  have : P.isoClasses.map v.op (isoClass (R.homEquiv (𝟙 V)).1) =
      isoClass (X := X.baseChange u) (P.map (X.baseChangeHom u).op a) := by
    have h : P.isoClasses.map v.op (P.isoClasses.map c.op m) =
        P.isoClasses.map u.op (P.isoClasses.map k.op m) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp (f := v) (g := c),
        ← op_comp (f := u) (g := k), huv]
    rw [← isoClasses_map_isoClass_baseChange, ← hk, ← hm]
    exact h
  obtain ⟨σ, hσ, h⟩ := (isoClasses_map_isoClass_eq_iff (X := X.baseChange u) _ _ v).1 this
  have h₁ := D.toDoubleQuotient_map R hf hl hs (X.baseChangeHom u) a
  rw [← h, map_fst_homEquiv_id, toDoubleQuotient_fst_homEquiv, hσ, EllObj.baseChangeHom_base] at h₁
  exact Over.OverMorphism.ext <| (cancel_epi (pullback.fst k.left c.left)).1 <|
    (congrArg CommaMorphism.left huv).trans h₁

/-- **The quotient of a rigidified moduli scheme represents the isomorphism classes of
structures.** Let `𝒫` be rigid and relatively representable, let `δ` be relatively representable,
flat, locally of finite presentation and surjective over `Ell/B`, and suppose that `(𝒫, δ)` is
represented by an object `V` of `Ell/B` with affine base `𝕄(𝒫, δ)`, and that the scheme `𝕄(𝒫, δ, δ)`
of two rigidifications is finite over it. Then the quotient `𝕄(𝒫, δ) / 𝕄(𝒫, δ, δ)` represents the
presheaf of isomorphism classes of elliptic curves with a `𝒫`-structure. More precisely, there is a
universal class `m` over the quotient such that

* the pull-back of `m` along the projection `𝕄(𝒫, δ) ⟶ 𝕄(𝒫, δ) / 𝕄(𝒫, δ, δ)` is the class of the
  universal `𝒫`-structure on `V`;
* the morphism along which `m` pulls back to the class of a `𝒫`-structure `a` is the classifying
  morphism `toDoubleQuotient` of `a`. -/
theorem exists_isRepresentedBy_doubleQuotient (hf : D.HasProperty @Flat)
    (hl : D.HasProperty @LocallyOfFinitePresentation) (hs : D.HasProperty @Surjective)
    (DP : P.RelRepData) (hP : P.IsRigid) :
    ∃ m : P.isoClasses.obj (op (Over.mk (D.doubleQuotientStructureMap R hP))),
      P.isoClasses.IsRepresentedBy m ∧
      P.isoClasses.map (Over.homMk (D.doubleQuotientπ R)
        (D.doubleQuotientπ_doubleQuotientStructureMap R hP) :
          (EllObj.forget B).obj V ⟶ Over.mk (D.doubleQuotientStructureMap R hP)).op m =
        isoClass (R.homEquiv (𝟙 V)).1 ∧
      ∀ {X : EllObj B} (a : P.obj (op X))
        (k : (EllObj.forget B).obj X ⟶ Over.mk (D.doubleQuotientStructureMap R hP)),
        P.isoClasses.map k.op m = isoClass a ↔
          k = Over.homMk (D.toDoubleQuotient R hf hl hs a)
            (D.toDoubleQuotient_doubleQuotientStructureMap R hf hl hs hP a) := by
  obtain ⟨m, hm⟩ := D.exists_map_overDoubleQuotientπ_eq R DP hP
  have key {X : EllObj B} (a : P.obj (op X))
      (k : (EllObj.forget B).obj X ⟶ Over.mk (D.doubleQuotientStructureMap R hP)) :
      P.isoClasses.map k.op m = isoClass a ↔ k = D.overToDoubleQuotient R hf hl hs hP a :=
    ⟨D.eq_overToDoubleQuotient R hf hl hs hP hm,
      fun h ↦ h ▸ D.map_overToDoubleQuotient R hf hl hs DP hP hm a⟩
  refine ⟨m, ⟨(Function.bijective_iff_existsUnique _).2 fun x ↦ ?_⟩, hm, key⟩
  induction x using isoClasses_induction with | isoClass X a
  exact ⟨_, (key a _).2 rfl, fun k ↦ (key a k).1⟩

end Quotient

end RelRepData

/-! ### Representability of rigid moduli problems -/

/-- **Representability with a rigidifier.** Let `𝒫` be relatively representable, affine over `Ell/B`
and rigid, and let `δ` be relatively representable, finite, flat, locally of finite presentation and
surjective over `Ell/B`, and represented by an elliptic curve over an affine scheme. Then the
isomorphism classes of elliptic curves with a `𝒫`-structure are represented by an affine scheme. -/
theorem IsRigid.exists_isAffine_isoClasses_representableBy (hP : P.IsRigid) (DP : P.RelRepData)
    (hA : DP.HasProperty @IsAffineHom) (D : Q.RelRepData) (hfin : D.HasProperty @IsFinite)
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) {U : EllObj B} [IsAffine U.base] (R : Q.RepresentableBy U) :
    ∃ M : Over B, IsAffine M.left ∧ Nonempty (P.isoClasses.RepresentableBy M) := by
  let V := U.baseChangeFunctor.obj (DP.rep U)
  have : IsAffine V.base :=
    @isAffine_of_isAffineHom _ _ (DP.rep U).hom (DP.hasProperty_iff.1 hA U) _
  have := D.hasProperty_iff.1 hfin V
  have := D.hasProperty_iff.1 hf V
  have := D.hasProperty_iff.1 hl V
  obtain ⟨m, hm, -⟩ := D.exists_isRepresentedBy_doubleQuotient (DP.tensorRepresentableBy R)
    hf hl hs DP hP
  exact ⟨Over.mk (D.doubleQuotientStructureMap (DP.tensorRepresentableBy R) hP),
    inferInstanceAs (IsAffine (D.doubleQuotient (DP.tensorRepresentableBy R))),
    ⟨hm.representableBy⟩⟩

/-- Let `𝒫` be relatively representable, affine over `Ell/B` and rigid, over an affine scheme `B`
on which some integer `N ≥ 4` is invertible. Then the isomorphism classes of elliptic curves with a
`𝒫`-structure are represented by an affine scheme. The rigidifier is the naive problem
`[Γ₁(N)]`. -/
private theorem IsRigid.exists_isAffine_isoClasses_representableBy_of_natCast_ne_zero [IsAffine B]
    (hP : P.IsRigid) (D : P.RelRepData) (hD : D.HasProperty @IsAffineHom) {N : ℕ} (hN4 : 4 ≤ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    ∃ M : Over B, IsAffine M.left ∧ Nonempty (P.isoClasses.RepresentableBy M) := by
  have : NeZero N := ⟨by omega⟩
  have := EllObj.isAffine_yOne_base B N hN
  have het := gammaOneNaiveRelRepData (B := B) (N := N) |>.hasProperty_iff.1
    (hasProperty_etale_gammaOneNaiveRelRepData hN)
  exact hP.exists_isAffine_isoClasses_representableBy D hD (gammaOneNaiveRelRepData (N := N))
    (hasProperty_isFinite_gammaOneNaiveRelRepData hN)
    ((RelRepData.hasProperty_iff _).2 fun X ↦ have := het X; inferInstance)
    ((RelRepData.hasProperty_iff _).2 fun X ↦ have := het X; inferInstance)
    (hasProperty_surjective_gammaOneNaiveRelRepData hN) (gammaOneNaiveRepresentableBy hN4)

/-- **Theorem 4.7.0 of Katz and Mazur.** A moduli problem over `Ell/B` which is relatively
representable, affine over `Ell/B` and rigid is representable, by an elliptic curve over a scheme
affine over `B`. The base `B` is arbitrary. -/
theorem IsRigid.exists_isAffineHom_representableBy (hP : P.IsRigid) (D : P.RelRepData)
    (hD : D.HasProperty @IsAffineHom) :
    ∃ U : EllObj B, IsAffineHom U.structureMap ∧ Nonempty (P.RepresentableBy U) := by
  -- every point of `B` has an affine open neighbourhood on which `4` or `9` is invertible
  have hloc (b : B) : ∃ W : B.Opens, IsAffineOpen W ∧ b ∈ W ∧ ∃ N : ℕ, 4 ≤ N ∧
      ∀ w : W, (N : W.toScheme.residueField w) ≠ 0 := by
    obtain ⟨N, hN4, hN⟩ : ∃ N : ℕ, 4 ≤ N ∧ (N : B.residueField b) ≠ 0 := by
      by_contra! h
      have h₄ := h 4 le_rfl
      have h₉ := h 9 (by norm_num)
      push_cast at h₄ h₉
      exact one_ne_zero (α := B.residueField b) (by linear_combination h₉ - 2 * h₄)
    obtain ⟨W, hW, hb, hNW⟩ := Scheme.exists_isAffineOpen_natCast_residueField_ne_zero hN
    exact ⟨W, hW, hb, N, hN4, hNW⟩
  choose W hW hb N hN4 hN using hloc
  -- so the isomorphism classes are represented by an affine scheme over each of these opens
  have hrep (b : B) : ∃ M : Over (W b).toScheme, IsAffineHom M.hom ∧
      Nonempty (((Over.map (W b).ι).op ⋙ P.isoClasses).RepresentableBy M) := by
    have : IsAffine (W b) := hW b
    obtain ⟨M, _, ⟨e⟩⟩ :=
      (hP.restrict (W b).ι).exists_isAffine_isoClasses_representableBy_of_natCast_ne_zero
        (D.restrict _) ((RelRepData.hasProperty_iff _).2 fun X ↦ by
          rw [RelRepData.restrict_rep]
          exact D.hasProperty_iff.1 hD _)
        (hN4 b) (hN b)
    exact ⟨M, inferInstance, ⟨e.ofIso (P.isoClassesRestrictIso (W b).ι)⟩⟩
  choose M hM e using hrep
  -- and these schemes glue, since the isomorphism classes form a sheaf
  obtain ⟨M₀, hM₀, ⟨e₀⟩⟩ := Scheme.OpenCover.exists_hom_mem_nonempty_representableBy
    (B.openCoverOfIsOpenCover W
      (top_le_iff.1 fun b _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨b, hb b⟩))
    (Presieve.isSheaf_of_le _
      (GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fpqcTopology B)
      (hP.isSheaf_isoClasses D))
    (fun b ↦ (e b).some) @IsAffineHom hM
  obtain ⟨U, rfl, hU⟩ := hP.exists_representableBy e₀
  exact ⟨U, hM₀, hU⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
