/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
public import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Simultaneous moduli problems with a representable factor

Let `𝒫` be a relatively representable moduli problem over `Ell/B`, with representing schemes
`𝒫_{E/S}`, and let `𝒬` be a moduli problem represented by an object `U = (E_U/M)` of `Ell/B`.
Then the simultaneous problem `(𝒫, 𝒬)`, the product presheaf `𝒫 ⊗ 𝒬`, is representable: it is
represented by the base change of `E_U` to the representing scheme `𝒫_U = 𝒫_{E_U/M}`
(`ModuliProblem.RelRepData.tensorRepresentableBy`). The universal object carries the universal
`𝒫`-structure of `𝒫_U` (`ModuliProblem.RelRepData.universal`) and the pull-back of the universal
`𝒬`-structure of `U`. Conversely, if an object `W` represents the pairs of a `𝒫`-structure and an
arrow to `X = (E/S)`, then the base of `W` represents the fibre `T ↦ 𝒫(E_T/T)` of `𝒫` over `X`
(`ModuliProblem.fibreRepresentableBy`).

These are the formal steps in Katz and Mazur's passage from relative representability to
representability. For a rigidifying problem `δ` represented by an object over an affine base, the
simultaneous problem `(𝒫, δ)` is represented over `𝒫_U`, which is affine when `𝒫` is affine over
`Ell/B`. If moreover `𝒫` is rigid, then the scheme `𝕄(𝒫, δ, δ)` representing `(𝒫, δ, δ)` maps by a
monomorphism to `𝕄(𝒫, δ) ×_B 𝕄(𝒫, δ)` through its two projections
(`ModuliProblem.IsRigid.mono_pullback_lift`). Thus `𝕄(𝒫, δ, δ)` is a relation on `𝕄(𝒫, δ)`, and
Katz and Mazur represent `𝒫` by the quotient of `𝕄(𝒫, δ)` by this relation.

The proof applies the criterion `ModuliProblem.representableByBaseChange` to the projection
`𝒫 ⊗ 𝒬 ⟶ 𝒬`: over a base change `U_T`, a pair whose `𝒬`-structure is the pull-back of the universal
one is a `𝒫`-structure on `U_T`, that is, a morphism `T ⟶ 𝒫_U` over `M`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensorRepresentableBy`: the simultaneous
  problem `𝒫 ⊗ 𝒬` is represented by the base change of `U` to `𝒫_U`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.rigidification`: for a relatively
  representable `𝒬`, the arrow classifying a given `𝒫`-structure on `X` together with the universal
  `𝒬`-structure on `X`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.fibreRepresentableBy`: an object representing the pairs
  of a `𝒫`-structure and an arrow to `X` represents the fibre of `𝒫` over `X`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv`: the
  bijection of `tensorRepresentableBy` pulls back the two universal level structures.
* `TauCeti.AlgebraicGeometry.ModuliProblem.map_fst_homEquiv_id`: over an object representing
  `(𝒫, 𝒬)`, the `𝒫`-structure classified by an arrow is the pull-back of the universal one.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.mono_pullback_lift`: for a rigid `𝒫`, the
  projections forgetting `𝒬₂` and `𝒬₁` induce a monomorphism from the base of the object
  representing `(𝒫, 𝒬₁, 𝒬₂)` to the fibre product over `B` of the bases of the objects
  representing `(𝒫, 𝒬₁)` and `(𝒫, 𝒬₂)`.

## References

* N. M. Katz, B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4, proof of Theorem 4.7.0.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {P Q : ModuliProblem B}

/-- Let `V` represent the simultaneous problem `(𝒫, 𝒬)`. The pull-back along `g : W ⟶ V` of the
universal `𝒫`-structure on `V` is the `𝒫`-structure classified by `g`. -/
theorem map_fst_homEquiv_id {V W : EllObj B} (R : (P ⊗ Q).RepresentableBy V) (g : W ⟶ V) :
    P.map g.op (R.homEquiv (𝟙 V)).1 = (R.homEquiv g).1 := by
  rw [R.homEquiv_eq g, Functor.Monoidal.tensorObj_map_apply_fst]

namespace RelRepData

variable (D : P.RelRepData)

variable {U : EllObj B} (R : Q.RepresentableBy U)

/-- **The simultaneous problem with a representable problem is representable.** If `𝒫` is
relatively representable and `𝒬` is represented by an object `U = (E_U/M)` of `Ell/B`, then the
simultaneous problem `(𝒫, 𝒬)`, the product presheaf `𝒫 ⊗ 𝒬`, is represented by the base change of
`E_U` to the representing scheme `𝒫_U` over `M`. An arrow `f : X ⟶ U_{𝒫_U}` corresponds to the pair
formed by the pull-back of the universal `𝒫`-structure along `f` and the `𝒬`-structure classifying
the composite of `f` with the projection to `U` (`tensorRepresentableBy_homEquiv`). -/
noncomputable def tensorRepresentableBy :
    (P ⊗ Q).RepresentableBy (U.baseChangeFunctor.obj (D.rep U)) :=
  representableByBaseChange (snd P Q) R (D.universal U, R.homEquiv (U.baseChangeFunctorHom _))
    (Functor.Monoidal.snd_app_apply _) fun T α hα ↦ by
      obtain ⟨k, hk, huniq⟩ := (D.representableBy U).homEquiv.bijective.existsUnique α.1
      rw [Functor.Monoidal.snd_app_apply] at hα
      refine ⟨k, Prod.ext ?_ ?_, fun k' hk' ↦ huniq k' ?_⟩
      · rw [Functor.Monoidal.tensorObj_map_apply_fst, D.map_baseChangeFunctor_map_universal, hk]
      · rw [Functor.Monoidal.tensorObj_map_apply_snd, ← R.homEquiv_comp,
          EllObj.baseChangeFunctor_map_baseChangeFunctorHom, hα]
      · exact (D.map_baseChangeFunctor_map_universal k').symm.trans <|
          (Functor.Monoidal.tensorObj_map_apply_fst _ _).symm.trans (congrArg Prod.fst hk')

/-- The bijection of `tensorRepresentableBy` sends an arrow `f : X ⟶ U_{𝒫_U}` to the pull-back of
the universal `𝒫`-structure along `f`, paired with the `𝒬`-structure classifying the composite of
`f` with the projection to `U`. -/
theorem tensorRepresentableBy_homEquiv {X : EllObj B}
    (f : X ⟶ U.baseChangeFunctor.obj (D.rep U)) :
    (D.tensorRepresentableBy R).homEquiv f =
      (P.map f.op (D.universal U), R.homEquiv (f ≫ U.baseChangeFunctorHom (D.rep U))) := by
  rw [tensorRepresentableBy, representableByBaseChange_homEquiv,
    Functor.Monoidal.tensorObj_map_apply, R.homEquiv_comp]

/-- **The universal rigidification of a level structure.** Let `𝒬` be relatively representable, let
`V` represent the simultaneous problem `(𝒫, 𝒬)`, and let `α` be a `𝒫`-structure on `X`. This is
the arrow `X_{𝒬_X} ⟶ V` from the base change of `X` to the scheme `𝒬_X` of `𝒬`-structures on `X`
which classifies the pull-back of `α` together with the universal `𝒬`-structure
(`homEquiv_rigidification`). -/
noncomputable def rigidification (D : Q.RelRepData) {V : EllObj B}
    (R : (P ⊗ Q).RepresentableBy V) {X : EllObj B} (α : P.obj (op X)) :
    X.baseChangeFunctor.obj (D.rep X) ⟶ V :=
  R.homEquiv.symm (P.map (X.baseChangeFunctorHom (D.rep X)).op α, D.universal X)

/-- The arrow `rigidification` classifies the pull-back of `α` to the scheme of `𝒬`-structures on
`X`, paired with the universal `𝒬`-structure. -/
theorem homEquiv_rigidification (D : Q.RelRepData) {V : EllObj B}
    (R : (P ⊗ Q).RepresentableBy V) {X : EllObj B} (α : P.obj (op X)) :
    R.homEquiv (D.rigidification R α) =
      (P.map (X.baseChangeFunctorHom (D.rep X)).op α, D.universal X) :=
  R.homEquiv.apply_symm_apply _

end RelRepData

/-! ### Fibres from simultaneous problems -/

section FibreRepresentableBy

variable {X W : EllObj B} {g : W ⟶ X} {p : W.base ⟶ X.base} (hp : g.base = p)

/-- The arrow `X_T ⟶ W` over `X` given by a morphism from `T` to the base of `W`. -/
private noncomputable def fibreLift {T : Over X.base} (t : T ⟶ Over.mk p) :
    X.baseChangeFunctor.obj T ⟶ W :=
  EllObj.Hom.lift g (X.baseChangeFunctorHom T) t.left
    ((congrArg (t.left ≫ ·) hp).trans ((Over.w t).trans (EllObj.baseChangeFunctorHom_base T).symm))

private theorem fibreLift_base {T : Over X.base} (t : T ⟶ Over.mk p) :
    (fibreLift hp t).base = t.left :=
  EllObj.Hom.lift_base _ _ _ _

private theorem fibreLift_comp {T : Over X.base} (t : T ⟶ Over.mk p) :
    fibreLift hp t ≫ g = X.baseChangeFunctorHom T :=
  EllObj.Hom.lift_comp _ _ _ _

private theorem eq_fibreLift {T : Over X.base} {t : T ⟶ Over.mk p}
    {f : X.baseChangeFunctor.obj T ⟶ W} (hf : f ≫ g = X.baseChangeFunctorHom T)
    (ht : f.base = t.left) : f = fibreLift hp t :=
  EllObj.Hom.eq_lift _ _ _ _ _ hf ht

variable (R : (P ⊗ yoneda.obj X ⋙ uliftFunctor.{u + 1}).RepresentableBy W)
  (hg : (R.homEquiv (𝟙 W)).2 = ⟨g⟩)

include hg in
private theorem homEquiv_snd {Y : EllObj B} (f : Y ⟶ W) : (R.homEquiv f).2 = ⟨f ≫ g⟩ := by
  rw [R.homEquiv_eq, Functor.Monoidal.tensorObj_map_apply_snd, hg]
  -- the presheaf `yoneda.obj X ⋙ uliftFunctor` acts on `⟨g⟩` by composition, by definition
  rfl

include hg in
private theorem homEquiv_symm_comp {Y : EllObj B} (α : P.obj (op Y)) (a : Y ⟶ X) :
    R.homEquiv.symm (α, ⟨a⟩) ≫ g = a := by
  have h := homEquiv_snd R hg (R.homEquiv.symm (α, ⟨a⟩))
  rw [Equiv.apply_symm_apply] at h
  exact (ULift.up_injective h).symm

/-- The morphism from `T` to the base of `W` given by a `𝒫`-structure on `X_T`. -/
private noncomputable def fibrePoint {T : Over X.base}
    (α : P.obj (op (X.baseChangeFunctor.obj T))) : T ⟶ Over.mk p :=
  Over.homMk (R.homEquiv.symm (α, ⟨X.baseChangeFunctorHom T⟩)).base <|
    (congrArg (_ ≫ ·) hp).symm.trans <|
      (congrArg EllObj.Hom.base (homEquiv_symm_comp R hg α (X.baseChangeFunctorHom T))).trans
        (EllObj.baseChangeFunctorHom_base T)

private theorem fibrePoint_left {T : Over X.base} (α : P.obj (op (X.baseChangeFunctor.obj T))) :
    (fibrePoint hp R hg α).left = (R.homEquiv.symm (α, ⟨X.baseChangeFunctorHom T⟩)).base :=
  Over.homMk_left _ _

private theorem fibreLift_fibrePoint {T : Over X.base}
    (α : P.obj (op (X.baseChangeFunctor.obj T))) :
    fibreLift hp (fibrePoint hp R hg α) = R.homEquiv.symm (α, ⟨X.baseChangeFunctorHom T⟩) :=
  (eq_fibreLift hp (homEquiv_symm_comp R hg α _) (fibrePoint_left hp R hg α).symm).symm

private theorem fibrePoint_homEquiv_fibreLift {T : Over X.base} (t : T ⟶ Over.mk p) :
    fibrePoint hp R hg (R.homEquiv (fibreLift hp t)).1 = t := by
  have h : R.homEquiv.symm ((R.homEquiv (fibreLift hp t)).1, ⟨X.baseChangeFunctorHom T⟩) =
      fibreLift hp t := by
    refine R.homEquiv.symm_apply_eq.mpr (Prod.ext rfl ?_)
    rw [homEquiv_snd R hg, fibreLift_comp]
  ext1
  exact (fibrePoint_left hp R hg _).trans <|
    (congrArg EllObj.Hom.base h).trans (fibreLift_base hp t)

private theorem fibreLift_naturality {T T' : Over X.base} (k : T ⟶ T') (t : T' ⟶ Over.mk p) :
    fibreLift hp (k ≫ t) = X.baseChangeFunctor.map k ≫ fibreLift hp t :=
  (eq_fibreLift hp (by rw [Category.assoc, fibreLift_comp,
    EllObj.baseChangeFunctor_map_baseChangeFunctorHom]) (by
      rw [EllObj.comp_base, fibreLift_base, EllObj.baseChangeFunctor_map_base, Over.comp_left]
      -- the composites are typed through `T'.left` and through the base of
      -- `X.baseChangeFunctor.obj T'`, which is `T'.left` by definition
      rfl)).symm

/-- **Fibres from simultaneous problems.** Let `W` represent the pairs of a `𝒫`-structure and an
arrow to `X = (E/S)`, with universal arrow `g : W ⟶ X`. Then the base of `W`, as a scheme over `S`
through the morphism of bases `p` of `g`, represents the fibre `T ↦ 𝒫(E_T/T)` of `𝒫` over `X`. This
is the converse of `RelRepData.tensorRepresentableBy`, applied to the problem represented by `X`. -/
noncomputable def fibreRepresentableBy : (P.fibre X).RepresentableBy (Over.mk p) where
  homEquiv :=
    { toFun t := (R.homEquiv (fibreLift hp t)).1
      invFun α := fibrePoint hp R hg α
      left_inv t := fibrePoint_homEquiv_fibreLift hp R hg t
      right_inv α := (congrArg (fun f ↦ (R.homEquiv f).1) (fibreLift_fibrePoint hp R hg α)).trans
        (congrArg Prod.fst (R.homEquiv.apply_symm_apply _)) }
  homEquiv_comp k t :=
    -- the maps of `P.fibre X` are those of `P` along base changes, by definition of `fibre`
    (congrArg Prod.fst ((congrArg R.homEquiv (fibreLift_naturality hp k t)).trans
      (R.homEquiv_comp _ _))).trans (Functor.Monoidal.tensorObj_map_apply_fst _ _)

/-- The `𝒫`-structure on `X_T` attached to a morphism `t` from `T` to the base of `W` is the one
classified by the arrow `X_T ⟶ W` over `X` with morphism of bases `t`. -/
theorem fibreRepresentableBy_homEquiv {T : Over X.base} (t : T ⟶ Over.mk p)
    (f : X.baseChangeFunctor.obj T ⟶ W) (hf : f ≫ g = X.baseChangeFunctorHom T)
    (ht : f.base = t.left) :
    (fibreRepresentableBy hp R hg).homEquiv t = (R.homEquiv f).1 :=
  congrArg (fun f ↦ (R.homEquiv f).1) (eq_fibreLift hp hf ht).symm

end FibreRepresentableBy

/-! ### Rigidity and the two projections -/

section Rigid

variable {Q₁ Q₂ : ModuliProblem B} {V V₁ V₂ : EllObj B}
  {R : (P ⊗ (Q₁ ⊗ Q₂)).RepresentableBy V} {R₁ : (P ⊗ Q₁).RepresentableBy V₁}
  {R₂ : (P ⊗ Q₂).RepresentableBy V₂} {a₁ : V ⟶ V₁} {a₂ : V ⟶ V₂}

/-- The elementwise form of `IsRigid.mono_pullback_lift`: two morphisms `x y : T ⟶ V.base` with the
same composites with the morphisms of bases of `a₁` and of `a₂` are equal. -/
private theorem IsRigid.eq_of_comp_base_eq (hP : P.IsRigid)
    (ha₁ : R₁.homEquiv a₁ = (P ◁ fst Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V)))
    (ha₂ : R₂.homEquiv a₂ = (P ◁ snd Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V)))
    {T : Scheme.{u}} {x y : T ⟶ V.base} (h₁ : x ≫ a₁.base = y ≫ a₁.base)
    (h₂ : x ≫ a₂.base = y ≫ a₂.base) : x = y := by
  -- Through `V₁` and `V₂`, the base changes `ex`, `ey` of `V` along `x` and `y` are identified
  -- over `T` by isomorphisms `σ₁`, `σ₂`, which both respect the `𝒫`-structures. Rigidity of `𝒫`
  -- forces `σ₁ = σ₂`; this common isomorphism respects all three level structures, so it carries
  -- `ey` to `ex`, and comparing morphisms of bases gives `x = y`.
  let ex := V.baseChangeFunctorHom (Over.mk x)
  let ey := V.baseChangeFunctorHom (Over.mk y)
  have hh {W : EllObj B} (a : V ⟶ W) (h : x ≫ a.base = y ≫ a.base) :
      𝟙 T ≫ (ey ≫ a).base = (ex ≫ a).base := by
    simp only [ex, ey, EllObj.comp_base, EllObj.baseChangeFunctorHom_base, Over.mk_hom]
    exact (Category.id_comp _).trans h.symm
  let σ₁ := EllObj.Hom.lift (ey ≫ a₁) (ex ≫ a₁) (𝟙 T) (hh a₁ h₁)
  let σ₂ := EllObj.Hom.lift (ey ≫ a₂) (ex ≫ a₂) (𝟙 T) (hh a₂ h₂)
  have hσ₁b : σ₁.base = 𝟙 T := EllObj.Hom.lift_base _ _ _ _
  have hσ₂b : σ₂.base = 𝟙 T := EllObj.Hom.lift_base _ _ _ _
  have hσ₁ : R₁.homEquiv (σ₁ ≫ ey ≫ a₁) = R₁.homEquiv (ex ≫ a₁) :=
    congrArg R₁.homEquiv (EllObj.Hom.lift_comp _ _ _ _)
  have hσ₂ : R₂.homEquiv (σ₂ ≫ ey ≫ a₂) = R₂.homEquiv (ex ≫ a₂) :=
    congrArg R₂.homEquiv (EllObj.Hom.lift_comp _ _ _ _)
  have hex := R.homEquiv_eq ex
  have hey := R.homEquiv_eq ey
  rw [R₁.homEquiv_comp, R₁.homEquiv_comp, R₁.homEquiv_comp, ha₁] at hσ₁
  rw [R₂.homEquiv_comp, R₂.homEquiv_comp, R₂.homEquiv_comp, ha₂] at hσ₂
  generalize R.homEquiv (𝟙 V) = ξ at hσ₁ hσ₂ hex hey
  obtain ⟨hp₁, hq₁⟩ := Prod.ext_iff.1 hσ₁
  obtain ⟨hp₂, hq₂⟩ := Prod.ext_iff.1 hσ₂
  simp only [Functor.Monoidal.tensorObj_map_apply_fst, Functor.Monoidal.tensorObj_map_apply_snd,
    Functor.Monoidal.whiskerLeft_app_apply_fst, Functor.Monoidal.whiskerLeft_app_apply_snd,
    Functor.Monoidal.fst_app_apply, Functor.Monoidal.snd_app_apply] at hp₁ hq₁ hp₂ hq₂
  -- `σ₁` and `σ₂` are arrows over the identity of `T` with the same effect on the `𝒫`-structures
  rw [hP.eq_of_base_eq_of_map_eq σ₁ σ₂ (hσ₁b.trans hσ₂b.symm) _ (hp₁.trans hp₂.symm)] at hq₁
  -- the common isomorphism carries the arrow `ey` to `ex`
  have hcomp : σ₂ ≫ ey = ex := by
    refine R.homEquiv.injective ?_
    rw [R.homEquiv_comp, hey, hex]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Functor.Monoidal.tensorObj_map_apply_fst, Functor.Monoidal.tensorObj_map_apply_snd]
    exacts [hp₂, hq₁, hq₂]
  have h := congrArg EllObj.Hom.base hcomp
  rw [EllObj.comp_base, hσ₂b] at h
  simp only [ex, ey, EllObj.baseChangeFunctorHom_base, Over.mk_hom] at h
  exact ((Category.id_comp y).symm.trans h).symm

/-- **Rigidity separates the two projections** (the monomorphism step in Katz and Mazur's proof
of Theorem 4.7.0). Let `𝒫` be rigid, and let `V`, `V₁` and `V₂` represent the simultaneous
problems `(𝒫, 𝒬₁, 𝒬₂)`, `(𝒫, 𝒬₁)` and `(𝒫, 𝒬₂)`. Let `a₁ : V ⟶ V₁` and `a₂ : V ⟶ V₂` be the arrows
which forget `𝒬₂`, respectively `𝒬₁`, that is, which classify the corresponding parts of the
universal level structure on `V`. Then the morphism of bases `V.base ⟶ V₁.base ×_B V₂.base` which
they induce is a monomorphism. For a rigidifying problem `δ = 𝒬₁ = 𝒬₂`, this is the statement that
`𝕄(𝒫, δ, δ) ⟶ 𝕄(𝒫, δ) ×_B 𝕄(𝒫, δ)` is a monomorphism. -/
theorem IsRigid.mono_pullback_lift (hP : P.IsRigid)
    (ha₁ : R₁.homEquiv a₁ = (P ◁ fst Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V)))
    (ha₂ : R₂.homEquiv a₂ = (P ◁ snd Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V))) :
    Mono (pullback.lift a₁.base a₂.base (by simp) :
      V.base ⟶ pullback V₁.structureMap V₂.structureMap) :=
  ⟨fun x y h ↦ hP.eq_of_comp_base_eq ha₁ ha₂ (by simpa using h =≫ pullback.fst _ _)
    (by simpa using h =≫ pullback.snd _ _)⟩

end Rigid

end ModuliProblem

end TauCeti.AlgebraicGeometry
