/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IndexNormal
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.WreathProduct
public import TauCeti.GroupTheory.Perm.WreathProduct.ChangeTransversal
public import TauCeti.Topology.Algebra.Group.WreathProduct.Monomial
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.GroupTheory.Index.Two

/-!
# Induced actions on powers of an affine group

Let `U` be a subgroup of finite index of a group `W`, and let `U` act on an affine group
`G = Spec H` over `R` through `ρ : U →* Aut H`. The **induced action** is an action of `W` on the
power of `G` with the index set `W ⧸ U`. It depends on a choice of a representative `r t` of each
coset `t`, and on points it is

`(w • p) t = ρ (r t⁻¹ * w * r (w⁻¹ • t)) • p (w⁻¹ • t)`.

## Main definitions

* `CommHopfAlgCat.inducedAction ρ s`: the induced action on the coordinate ring, for a left
  transversal `s` of `U`.
* `CommHopfAlgCat.includeBaseFactor ρ s`: the projection to the factor of the coset of `1`, on
  coordinate rings, in its form that is equivariant for `U`.
* `CommHopfAlgCat.indexTwoPointsEquiv`: the points of `G ^ (W ⧸ U)` as pairs of points of
  `G`, for a subgroup `U` of index two.

## Main results

* `CommHopfAlgCat.includeFactor_inducedAction`: the action on the factors of the coordinate ring.
* `TauCeti.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_pointsAction_inducedAction`: the
  action on points.
* `CommHopfAlgCat.includeBaseFactor_inducedAction_coe` and
  `CommHopfAlgCat.includeBaseFactor_inducedAction_leftTransversalRep`: the projection to the factor
  of the coset of `1` is equivariant for `U`, and the representatives of the cosets carry it to the
  projections to the other factors.
* `CommHopfAlgCat.ker_inducedAction`: for a nontrivial group `G` the kernel is the normal core of
  the kernel of `ρ`.
* `CommHopfAlgCat.isOpen_ker_inducedAction`: the kernel is open if `U` and the kernel of `ρ` are
  open.
* `CommHopfAlgCat.wreathTensorPower_monomialChangeTransversal_mul_inducedAction`: the induced
  actions for two transversals are conjugate.
* `CommHopfAlgCat.indexTwoPointsEquiv_pointsAction_of_mem` and
  `CommHopfAlgCat.indexTwoPointsEquiv_pointsAction_of_notMem`: the action of `W` on pairs,
  for a subgroup `U` of index two.
-/

public section

open CategoryTheory TauCeti Subgroup

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{max u w} R} {W : Type*} [Group W]
  {U : Subgroup W} [Finite (W ⧸ U)]

/-- **The induced action** of `W` on the coordinate ring of the power `G ^ (W ⧸ U)`, for an action
`ρ` of the subgroup `U` on `G = Spec H` and a left transversal `s` of `U`. -/
noncomputable def inducedAction (ρ : U →* Aut H) (s : U.LeftTransversal) :
    W →* Aut (tensorPower R H (W ⧸ U)) :=
  (wreathTensorPower R H (W ⧸ U)).comp ((WreathProduct.map ρ).comp (U.monomialHom s))

variable (ρ : U →* Aut H) (s : U.LeftTransversal)

/-- The induced action is the action of the wreath product through the monomial homomorphism. -/
theorem inducedAction_apply (w : W) :
    inducedAction ρ s w =
      wreathTensorPower R H (W ⧸ U) (WreathProduct.map ρ (U.monomialHom s w)) :=
  (rfl)

/-- The induced action sends the factor `t` of the coordinate ring to the factor `w • t`. -/
@[reassoc (attr := simp)]
theorem includeFactor_inducedAction (w : W) (t : W ⧸ U) :
    includeFactor R (fun _ : W ⧸ U ↦ H) t ≫ (inducedAction ρ s w).asIso.hom =
      (ρ ((U.monomialHom s w).left (w • t))).asIso.hom ≫
        includeFactor R (fun _ : W ⧸ U ↦ H) (w • t) := by
  rw [inducedAction_apply, includeFactor_wreathTensorPower.{u, w}, WreathProduct.map_left,
    WreathProduct.map_right, monomialHom_right]

/-- **The projection to the factor of the coset of `1`**, on coordinate rings, corrected by the
representative `r` of this coset: on points it is `p ↦ ρ r • p 1`. It is equivariant for `U`, by
`CommHopfAlgCat.includeBaseFactor_inducedAction_coe`. For `r = 1` it is the projection `p ↦ p 1`. -/
noncomputable def includeBaseFactor : H ⟶ tensorPower R H (W ⧸ U) :=
  (ρ ⟨(U.leftTransversalRep s ((1 : W) : W ⧸ U))⁻¹, by
    simpa using QuotientGroup.eq.mp (U.leftTransversalRep_mk s ((1 : W) : W ⧸ U))⟩).asIso.hom ≫
      includeFactor R (fun _ : W ⧸ U ↦ H) ((1 : W) : W ⧸ U)

/-- If the coset of `1` has the representative `1`, then `includeBaseFactor` is the inclusion of the
factor of this coset. -/
theorem includeBaseFactor_eq_includeFactor (h : U.leftTransversalRep s ((1 : W) : W ⧸ U) = 1) :
    includeBaseFactor ρ s = includeFactor R (fun _ : W ⧸ U ↦ H) ((1 : W) : W ⧸ U) := by
  have h1 : (⟨(U.leftTransversalRep s ((1 : W) : W ⧸ U))⁻¹, by simp [h]⟩ : U) = 1 :=
    Subtype.ext (by simp [h])
  simp [includeBaseFactor, h1]

/-- The action of `w` sends the base factor to the factor of the coset `t` of `w`. Here `r⁻¹ * w` is
in `U`, where `r` is the representative of `t`. For `w = 1` this is the formula that defines
`CommHopfAlgCat.includeBaseFactor`. -/
@[reassoc]
theorem includeBaseFactor_inducedAction {w : W} {t : W ⧸ U} (ht : (w : W ⧸ U) = t) :
    includeBaseFactor ρ s ≫ (inducedAction ρ s w).asIso.hom =
      (ρ ⟨(U.leftTransversalRep s t)⁻¹ * w,
          QuotientGroup.eq.mp ((U.leftTransversalRep_mk s t).trans ht.symm)⟩).asIso.hom ≫
        includeFactor R (fun _ : W ⧸ U ↦ H) t := by
  have hw : w • ((1 : W) : W ⧸ U) = t := by simpa using ht
  have h : (⟨(U.leftTransversalRep s t)⁻¹ * w,
      QuotientGroup.eq.mp ((U.leftTransversalRep_mk s t).trans ht.symm)⟩ : U) =
      (U.monomialHom s w).left t * ⟨(U.leftTransversalRep s ((1 : W) : W ⧸ U))⁻¹, by
        simpa using QuotientGroup.eq.mp (U.leftTransversalRep_mk s ((1 : W) : W ⧸ U))⟩ :=
    Subtype.ext <| by
      rw [monomialHom_left, Subgroup.coe_mul]
      simp only [lWord_def, inv_smul_eq_iff.mpr hw.symm, mul_inv_cancel_right]
  rw [includeBaseFactor, Category.assoc, includeFactor_inducedAction.{u, w}, hw, h, map_mul,
    Aut.mul_asIso, Iso.trans_hom, Category.assoc]

/-- **The projection to the factor of the coset of `1` is equivariant for `U`.** -/
@[reassoc (attr := simp)]
theorem includeBaseFactor_inducedAction_coe (x : U) :
    includeBaseFactor ρ s ≫ (inducedAction ρ s x).asIso.hom =
      (ρ x).asIso.hom ≫ includeBaseFactor ρ s := by
  rw [includeBaseFactor_inducedAction.{u, w} ρ s (t := ((1 : W) : W ⧸ U))
      (by simp [QuotientGroup.eq]), includeBaseFactor, ← Category.assoc, ← Iso.trans_hom,
    ← Aut.mul_asIso, ← map_mul]
  -- The two elements of `U` have the value `r⁻¹ * x`.
  congr

/-- The representative of a coset `t` sends the base factor to the factor `t`. -/
@[reassoc (attr := simp)]
theorem includeBaseFactor_inducedAction_leftTransversalRep (t : W ⧸ U) :
    includeBaseFactor ρ s ≫ (inducedAction ρ s (U.leftTransversalRep s t)).asIso.hom =
      includeFactor R (fun _ : W ⧸ U ↦ H) t := by
  have h : (⟨(U.leftTransversalRep s t)⁻¹ * U.leftTransversalRep s t, by simp⟩ : U) = 1 :=
    Subtype.ext (inv_mul_cancel _)
  rw [includeBaseFactor_inducedAction.{u, w} ρ s (U.leftTransversalRep_mk s t), h, map_one]
  simp

/-- **The kernel of the induced action** on a power of a nontrivial affine group is the normal core
of the kernel of `ρ`. -/
theorem ker_inducedAction (h : ¬ Function.Surjective (algebraMap R H)) :
    (inducedAction ρ s).ker = (ρ.ker.map U.subtype).normalCore := by
  rw [inducedAction, MonoidHom.ker_comp_of_injective _ _ (wreathTensorPower_injective.{u, w} h),
    ker_map_comp_monomialHom]

variable {ρ} in
/-- The kernel of the induced action is open if `U` is open and an open subgroup of `U` acts
trivially on `G`. -/
theorem isOpen_ker_inducedAction [TopologicalSpace W] [SeparatelyContinuousMul W]
    (hU : IsOpen (U : Set W)) (hρ : IsOpen (ρ.ker : Set U)) :
    IsOpen ((inducedAction ρ s).ker : Set W) :=
  isOpen_mono ((Subgroup.ker_le_comap _ _).trans (MonoidHom.comap_ker _ _).le)
    (U.isOpen_ker_map_comp_monomialHom hU hρ s)

variable (s' : U.LeftTransversal)

/-- **Independence of the transversal.** The induced actions for two transversals are conjugate by
the automorphism of the coordinate ring of `G ^ (W ⧸ U)` that acts on the factor `t` through the
quotient of the two representatives of `t`. -/
theorem wreathTensorPower_monomialChangeTransversal_mul_inducedAction (w : W) :
    wreathTensorPower R H _ (WreathProduct.map ρ (U.monomialChangeTransversal s s')) *
        inducedAction ρ s' w =
      inducedAction ρ s w *
        wreathTensorPower R H _ (WreathProduct.map ρ (U.monomialChangeTransversal s s')) := by
  simp only [inducedAction_apply, ← map_mul, monomialChangeTransversal_mul_monomialHom]

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

open _root_.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{max u w} R} {W : Type*} [Group W]
  {U : Subgroup W} [Finite (W ⧸ U)] (ρ : U →* Aut H) (s : U.LeftTransversal)
  {A : Type v} [CommRing A] [Algebra R A]

/-- **The induced action on points**: the component of `w • p` at the coset `t` is
`ρ (r t⁻¹ * w * r (w⁻¹ • t)) • p (w⁻¹ • t)`, where `r` gives the representatives in `s`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_pointsAction_inducedAction (w : W)
    (p : WithConv (tensorPower R H (W ⧸ U) →ₐ[R] A)) (t : W ⧸ U) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H)
        (pointsAction (inducedAction ρ s) A w p) t =
      pointsAction ρ A ((U.monomialHom s w).left t)
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H) p
          (w⁻¹ • t)) := by
  rw [inducedAction, pointsAction_comp, MonoidHom.comp_apply,
    iteratedTensorProductPointsMulEquiv_pointsAction_wreathTensorPower]
  simp only [MonoidHom.comp_apply, WreathProduct.map_left, WreathProduct.map_right,
    monomialHom_right_inv]
  exact DFunLike.congr_fun (pointsAction_congr (by simp) A) _

/-- On points, `CommHopfAlgCat.includeBaseFactor` is the homomorphism `p ↦ ρ r • p 1`, where `r` is
the representative of the coset of `1`. -/
theorem mapDomain_includeBaseFactor (p : WithConv (tensorPower R H (W ⧸ U) →ₐ[R] A)) :
    BialgHom.mapDomain (includeBaseFactor ρ s).hom p =
      pointsAction ρ A ⟨U.leftTransversalRep s ((1 : W) : W ⧸ U), by
          simpa using U.mul_leftTransversalRep_inv_mem s 1⟩
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H) p
          ((1 : W) : W ⧸ U)) := by
  rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain, pointsAction_apply, ← map_inv,
    includeBaseFactor, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]
  -- The element `⟨r⁻¹, _⟩` of `U` is the inverse of `⟨r, _⟩` by definition.
  rfl

end TauCeti.CommHopfAlgCat

/-! ### Subgroups of index two -/

namespace CommHopfAlgCat

open TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{max u w} R} {W : Type*} [Group W]
  {U : Subgroup W} [Finite (W ⧸ U)] (ρ : U →* Aut H) {s : U.LeftTransversal}
  {A : Type v} [CommRing A] [Algebra R A]

variable (hU : U.index = 2) {c : W} (hc : c ∉ U)

variable (H A) in
/-- For a subgroup `U` of index two and `c ∉ U`, the points of `G ^ (W ⧸ U)` are the pairs of points
of `G`: the coordinates at the coset of `1` and at the coset of `c`. -/
noncomputable def indexTwoPointsEquiv : WithConv (tensorPower R H (W ⧸ U) →ₐ[R] A) ≃*
    WithConv (H →ₐ[R] A) × WithConv (H →ₐ[R] A) :=
  (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H)).trans <|
    .ofBijective
      ((Pi.evalMonoidHom _ ((1 : W) : W ⧸ U)).prod (Pi.evalMonoidHom _ (c : W ⧸ U))) <| by
    refine ⟨fun p q h ↦ funext fun t ↦ ?_, fun p ↦ ?_⟩
    · rcases eq_mk_one_or_eq_mk_of_index_two hU hc t with rfl | rfl
      exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    · classical
      refine ⟨fun t ↦ if t = ((1 : W) : W ⧸ U) then p.1 else p.2, Prod.ext ?_ ?_⟩
      · simp
      · exact ite_eq_right (mk_ne_mk_one_of_notMem hc)

@[simp]
theorem indexTwoPointsEquiv_apply (p : WithConv (tensorPower R H (W ⧸ U) →ₐ[R] A)) :
    indexTwoPointsEquiv H A hU hc p =
      (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H) p
          ((1 : W) : W ⧸ U),
        iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H) p
          (c : W ⧸ U)) :=
  (rfl)

/-- The coordinate at the coset of `1` of the point that belongs to a pair. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_indexTwoPointsEquiv_symm_mk_one
    (x : WithConv (H →ₐ[R] A) × WithConv (H →ₐ[R] A)) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H)
        ((indexTwoPointsEquiv H A hU hc).symm x) ((1 : W) : W ⧸ U) = x.1 := by
  have h := (indexTwoPointsEquiv H A hU hc).apply_symm_apply x
  rw [indexTwoPointsEquiv_apply] at h
  exact congrArg Prod.fst h

/-- The coordinate at the coset of `c` of the point that belongs to a pair. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_indexTwoPointsEquiv_symm_mk
    (x : WithConv (H →ₐ[R] A) × WithConv (H →ₐ[R] A)) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H)
        ((indexTwoPointsEquiv H A hU hc).symm x) (c : W ⧸ U) = x.2 := by
  have h := (indexTwoPointsEquiv H A hU hc).apply_symm_apply x
  rw [indexTwoPointsEquiv_apply] at h
  exact congrArg Prod.snd h

variable (h₁ : U.leftTransversalRep s ((1 : W) : W ⧸ U) = 1)
  (h₂ : U.leftTransversalRep s (c : W ⧸ U) = c)

include h₁ h₂

/-- For the representatives `1` and `c`, as in `Subgroup.indexTwoTransversal`, an element `w` of the
subgroup `U` of index two acts on the pairs of points by `(p, q) ↦ (w • p, (c⁻¹ * w * c) • q)`. -/
theorem indexTwoPointsEquiv_pointsAction_of_mem {w : W} (hw : w ∈ U)
    (p : WithConv (tensorPower R H (W ⧸ U) →ₐ[R] A)) :
    indexTwoPointsEquiv H A hU hc (pointsAction (inducedAction ρ s) A w p) =
      (pointsAction ρ A ⟨w, hw⟩ (indexTwoPointsEquiv H A hU hc p).1,
        pointsAction ρ A ⟨c⁻¹ * w * c, (Subgroup.normal_of_index_eq_two hU).conj_mem' w hw c⟩
          (indexTwoPointsEquiv H A hU hc p).2) := by
  have := Subgroup.normal_of_index_eq_two hU
  have h (t : W ⧸ U) : w⁻¹ • t = t :=
    QuotientGroup.smul_eq_self_of_mem_normalCore (by simpa [U.normalCore_eq_self] using hw) t
  simp only [indexTwoPointsEquiv_apply,
    iteratedTensorProductPointsMulEquiv_pointsAction_inducedAction.{u, v, w},
    Subgroup.monomialHom_left, lWord_def, h, h₁, h₂, inv_one, one_mul, mul_one]

/-- For the representatives `1` and `c`, an element `w` outside the subgroup `U` of index two acts
on the pairs of points by `(p, q) ↦ ((w * c) • q, (c⁻¹ * w) • p)`. In particular it exchanges the
two factors. -/
theorem indexTwoPointsEquiv_pointsAction_of_notMem {w : W} (hw : w ∉ U)
    (p : WithConv (tensorPower R H (W ⧸ U) →ₐ[R] A)) :
    indexTwoPointsEquiv H A hU hc (pointsAction (inducedAction ρ s) A w p) =
      (pointsAction ρ A ⟨w * c, (Subgroup.mul_mem_iff_of_index_two hU).2 (iff_of_false hw hc)⟩
          (indexTwoPointsEquiv H A hU hc p).2,
        pointsAction ρ A ⟨c⁻¹ * w, (Subgroup.mul_mem_iff_of_index_two hU).2
          (iff_of_false (mt U.inv_mem_iff.1 hc) hw)⟩ (indexTwoPointsEquiv H A hU hc p).1) := by
  have hw' := mt U.inv_mem_iff.1 hw
  have h1 : w⁻¹ • ((1 : W) : W ⧸ U) = c := smul_mk_one_of_notMem_of_index_two hU hc hw'
  have h2 : w⁻¹ • (c : W ⧸ U) = (1 : W) := smul_mk_of_notMem_of_index_two hU hc hw'
  simp only [indexTwoPointsEquiv_apply,
    iteratedTensorProductPointsMulEquiv_pointsAction_inducedAction.{u, v, w},
    Subgroup.monomialHom_left, lWord_def, h1, h2, h₁, h₂, inv_one, one_mul, mul_one]

end CommHopfAlgCat
