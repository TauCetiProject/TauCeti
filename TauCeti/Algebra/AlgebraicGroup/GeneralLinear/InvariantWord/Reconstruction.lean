/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Basic
public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Polystable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Polystable
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Semisimplification
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.GeometricallyReductive
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Reconstruction
import TauCeti.Data.Setoid.Basic

/-!
# Reconstruction of semisimple representations from their invariants

Let `k` be an algebraically closed field of any characteristic, let a group `Q` act trivially on
`GL_n`, and let `q : Γ →* Q` be a homomorphism. The general reconstruction of crossed cocycles
(`AlgHom.exists_isPolystable_evalCocycle_eq`) applies, because `GL_n` is geometrically reductive. It
gives polystable homomorphisms `Γ →* GL_n(k)`. This file proves that they are the homomorphisms
whose representation on `k ^ n` is semisimple. So the characters of the invariant word algebra are
the isomorphism classes of semisimple representations of dimension `n`, without a condition on `Γ`
or on the characteristic.

A polystable homomorphism is semisimple, because its semisimple limit along a cocharacter is
conjugate to it. Conversely, let `r` be semisimple. The character of `r` is the evaluation at some
polystable homomorphism `s`. Then `s` is also semisimple and has the same characteristic
polynomials as `r`, so `s` and `r` are conjugate.

## Main definitions

* `TauCeti.GeneralLinear.semisimpleClassEquiv`: the conjugacy classes of semisimple homomorphisms to
  `GL_n(k)` are the characters of the invariant word algebra.

## Main results

* `TauCeti.GeneralLinear.isPolystable_iff_isSemisimpleRepresentation_ofGL`: the polystable
  homomorphisms to `GL_n(k)` are the semisimple ones, for each action through which `Γ` acts
  trivially.
* `AlgHom.exists_isSemisimpleRepresentation_evalInvariantWord_eq`: each character is the evaluation
  at a semisimple homomorphism.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
* J. Quast, *Deformations of G-valued pseudocharacters*, arXiv:2310.14886, Theorem 3.7.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Propositions VIII.3.2 and VIII.3.8.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra TauCeti.Cocharacter
open TauCeti.crossedCocycleFunctor TauCeti.CommHopfAlgCat

universe u v w

namespace TauCeti.GeneralLinear

variable {k : Type u} [Field k] [IsAlgClosed k] {Q : Type v} [Group Q] {Γ : Type w} [Group Γ]
  {q : Γ →* Q} {n : ℕ}

/-- The functor of points of `GL_n` over `k`. -/
local notation "𝐏[" k ", " n "]" =>
  HopfAlgebra.pointsFunctor (R := k) (H := coordinateHopfAlgebra k n)

/-- A polystable homomorphism to `GL_n(k)` is semisimple, since it is conjugate to its semisimple
limit along a cocharacter. -/
private theorem isSemisimpleRepresentation_of_isPolystable
    {c : CrossedCocycle ((1 : Q →* MulAut (𝐏[k, n].obj (.of k k))).comp q)}
    {r : Γ →* GL (Fin n) k} (hr : ∀ γ, c γ = (pointsMulEquiv n).symm (r γ))
    (hc : IsPolystable (fun _ ↦ 1) (map_one_apply _) c) :
    (Representation.ofGL r).IsSemisimpleRepresentation := by
  obtain ⟨l, hl, s, hs, hss⟩ := r.exists_isSemisimpleRepresentation_limit
  -- The crossed cocycle of a homomorphism, for the action on points of the trivial action.
  let d (t : Γ →* GL (Fin n) k) : CrossedCocycle
      ((pointsAction (1 : Q →* Aut (coordinateHopfAlgebra k n)) k).comp q) :=
    .ofMonoidHom (toPoints k t) fun _ _ ↦ by
      rw [pointsAction_one, MonoidHom.comp_apply, _root_.one_apply, MulAut.one_apply]
  have hd (t : Γ →* GL (Fin n) k) (γ : Γ) : d t γ = (pointsMulEquiv n).symm (t γ) :=
    (CrossedCocycle.ofMonoidHom_apply _ _ _).trans (toPoints_apply t γ)
  have hlim : CrossedCocycle.IsCocharacterLimit l (d r) (d s) :=
    (CrossedCocycle.isCocharacterLimit_iff_of_comp_eq fun γ ↦ by ext; simp).2 fun γ ↦ by
      simpa only [hd] using ⟨hl γ, hs γ⟩
  obtain ⟨g, hg⟩ := hlim.exists_smul_eq_of_isPolystable
    ((isPolystable_congr (fun R ↦ congrArg (MonoidHom.comp · q)
      (pointsAction_one (H := coordinateHopfAlgebra k n) R))
        fun γ ↦ (hd r γ).trans (hr γ).symm).2 hc)
  have hconj (γ : Γ) : pointsMulEquiv n g * r γ = s γ * pointsMulEquiv n g := by
    have h := DFunLike.congr_fun hg γ
    rw [CrossedCocycle.smul_apply, hd, hd, MonoidHom.comp_apply, pointsAction_one,
      _root_.one_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h
    simpa using congrArg (pointsMulEquiv n) h
  exact (Matrix.GeneralLinearGroup.ofGLIntertwiner _ hconj).isSemisimpleRepresentation_iff.2 hss

/-- Each character of the invariant word algebra of `GL_n` is the evaluation at a polystable
homomorphism. This is the general reconstruction for the trivial action. -/
private theorem exists_isPolystable_evalInvariantWord_eq
    (χ : InvariantWordAlgebra 𝐏[k, n] (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] k) :
    ∃ (c : CrossedCocycle ((1 : Q →* MulAut (𝐏[k, n].obj (.of k k))).comp q))
      (r : Γ →* GL (Fin n) k), (∀ γ, c γ = (pointsMulEquiv n).symm (r γ)) ∧
        IsPolystable (fun _ ↦ 1) (map_one_apply _) c ∧ evalInvariantWord k q r = χ := by
  obtain ⟨c, hc, rfl⟩ :=
    χ.exists_isPolystable_evalCocycle_eq isGeometricallyReductive_coordinateHopfAlgebra
  -- The action of `Γ` through `q` is trivial, so `c` is a homomorphism.
  let c' : Γ →* 𝐏[k, n].obj (.of k k) := CrossedCocycle.equivMonoidHom <|
    c.comapOfEq (.id Γ) (by rw [MonoidHom.one_comp, MonoidHom.one_comp])
  have hc' (γ : Γ) : c' γ = c γ :=
    (CrossedCocycle.equivMonoidHom_apply _ γ).trans (c.comapOfEq_apply _ _ γ)
  have hr (γ : Γ) : c γ = (pointsMulEquiv n).symm ((pointsMulEquiv n).toMonoidHom.comp c' γ) :=
    (hc' γ).symm.trans ((pointsMulEquiv n).symm_apply_apply (c' γ)).symm
  refine ⟨c, (pointsMulEquiv n).toMonoidHom.comp c', hr, hc, hom_ext fun γ f ↦ ?_⟩
  rw [evalInvariantWord_ι, evalCocycle_ι]
  exact congrArg (f.val (.of k k)) <| funext fun i ↦ SemidirectProduct.ext
    ((hr _).symm.trans (c.left_toSemidirectHom _).symm) (c.right_toSemidirectHom _).symm

/-- **Reconstruction for `GL_n`.** Let `k` be an algebraically closed field of any characteristic.
Each character of the invariant word algebra of `GL_n`, for the trivial action of `Q`, is the
evaluation at a semisimple homomorphism. By `evalInvariantWord_eq_iff_exists_conj_eq` this
homomorphism is unique up to conjugation. In characteristic zero
`AlgHom.exists_evalInvariantWord_eq_and_forall_exists_conj` allows a base ring other than `k`. -/
theorem _root_.AlgHom.exists_isSemisimpleRepresentation_evalInvariantWord_eq
    (χ : InvariantWordAlgebra 𝐏[k, n] (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] k) :
    ∃ r : Γ →* GL (Fin n) k, (Representation.ofGL r).IsSemisimpleRepresentation ∧
      evalInvariantWord k q r = χ :=
  let ⟨_, r, hr, hc, h⟩ := exists_isPolystable_evalInvariantWord_eq χ
  ⟨r, isSemisimpleRepresentation_of_isPolystable hr hc, h⟩

/-- The equivalence of polystable and semisimple, for the trivial action of a group. -/
private theorem isPolystable_one_iff_isSemisimpleRepresentation_ofGL
    {c : CrossedCocycle ((1 : Q →* MulAut (𝐏[k, n].obj (.of k k))).comp q)}
    {r : Γ →* GL (Fin n) k} (hr : ∀ γ, c γ = (pointsMulEquiv n).symm (r γ)) :
    IsPolystable (fun _ ↦ 1) (map_one_apply _) c ↔
      (Representation.ofGL r).IsSemisimpleRepresentation := by
  refine ⟨isSemisimpleRepresentation_of_isPolystable hr, fun h ↦ ?_⟩
  obtain ⟨d, s, hs, hd, hrs⟩ := exists_isPolystable_evalInvariantWord_eq (evalInvariantWord k q r)
  obtain ⟨p, hp⟩ := (evalInvariantWord_eq_iff_exists_conj_eq
    (isSemisimpleRepresentation_of_isPolystable hs hd) h).1 hrs
  let g : 𝐏[k, n].obj (.of k k) := (pointsMulEquiv n).symm p
  have hcd : g • d = c := CrossedCocycle.ext fun γ ↦ by
    have h := congrArg (pointsMulEquiv (R := k) n).symm (hp γ)
    rw [map_mul, map_mul, map_inv, ← hs, ← hr] at h
    rw [CrossedCocycle.smul_apply, MonoidHom.comp_apply, _root_.one_apply, MulAut.one_apply]
    exact h.symm
  exact hcd ▸ (WithConv.isPolystable_smul_iff g).2 hd

/-- **Polystable homomorphisms to `GL_n` are the semisimple ones.** Let `k` be an algebraically
closed field of any characteristic, and let a monoid `Q'` act on `GL_n` such that `Γ` acts trivially
through `q'`. The crossed cocycle given by a homomorphism `r : Γ →* GL_n(k)` is polystable if and
only if the representation of `Γ` on `k ^ n` is semisimple. For the trivial action of `Q'` the
condition `h` is `fun _ ↦ MonoidHom.one_comp q'`. -/
theorem isPolystable_iff_isSemisimpleRepresentation_ofGL {Q' : Type*} [Monoid Q'] {q' : Γ →* Q'}
    {φ : ∀ R, Q' →* MulAut (𝐏[k, n].obj R)}
    {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (a : Q') (x : 𝐏[k, n].obj R),
      𝐏[k, n].map f (φ R a x) = φ T a (𝐏[k, n].map f x)}
    (h : ∀ R, (φ R).comp q' = 1) {c : CrossedCocycle ((φ (.of k k)).comp q')}
    {r : Γ →* GL (Fin n) k} (hr : ∀ γ, c γ = (pointsMulEquiv n).symm (r γ)) :
    IsPolystable φ hφ c ↔ (Representation.ofGL r).IsSemisimpleRepresentation := by
  -- Compare with the trivial action of the group `Γ`.
  let d : CrossedCocycle ((1 : Γ →* MulAut (𝐏[k, n].obj (.of k k))).comp (.id Γ)) :=
    c.comapOfEq (.id Γ) (by rw [h, MonoidHom.one_comp])
  have hd (γ : Γ) : d γ = c γ := c.comapOfEq_apply _ _ γ
  exact (isPolystable_congr (hφ' := map_one_apply _)
    (fun R ↦ (h R).trans (MonoidHom.one_comp _).symm) fun γ ↦ (hd γ).symm).trans
      (isPolystable_one_iff_isSemisimpleRepresentation_ofGL fun γ ↦ (hd γ).trans (hr γ))

variable (k q n) in
/-- **Characters of the invariant word algebra of `GL_n` are classes of semisimple
representations**, over an algebraically closed field `k` of any characteristic. The class of a
semisimple homomorphism `r : Γ →* GL_n(k)` corresponds to the evaluation at `r`. -/
noncomputable def semisimpleClassEquiv :
    Quotient ((monoidHomConjSetoid Γ (GL (Fin n) k)).comap (Subtype.val :
      {r : Γ →* GL (Fin n) k // (Representation.ofGL r).IsSemisimpleRepresentation} → _)) ≃
      (InvariantWordAlgebra 𝐏[k, n] (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] k) :=
  Setoid.surjectiveKerEqEquiv _ ⟨fun r ↦ evalInvariantWord k q r.val, fun χ ↦
      let ⟨r, hr, h⟩ := χ.exists_isSemisimpleRepresentation_evalInvariantWord_eq
      ⟨⟨r, hr⟩, h⟩,
    Setoid.ext fun r s ↦ by
      rw [Setoid.ker_def, Setoid.comap_rel,
        evalInvariantWord_eq_iff_monoidHomConjSetoid r.property s.property]⟩

/-- The bijection sends the class of `r` to the evaluation at `r`. -/
@[simp]
theorem semisimpleClassEquiv_mk
    (r : {r : Γ →* GL (Fin n) k // (Representation.ofGL r).IsSemisimpleRepresentation}) :
    semisimpleClassEquiv k q n (Quotient.mk _ r) = evalInvariantWord k q r.val :=
  Setoid.surjectiveKerEqEquiv_apply_mk ..

end TauCeti.GeneralLinear
