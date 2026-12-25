/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.TensorIdentity
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Inverse
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.Regular
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Contraction

/-!
# The comodule induced from the trivial comodule

Let `f : C → D` be a morphism of bialgebras over a commutative ring `R`, with `C` flat. For the
coordinate rings of affine groups it is a homomorphism `H → G`; think of a subgroup `H` of `G`. The
comodule `TauCeti.Comodule.inducedTrivial f` induced from the trivial `D`-comodule `R` consists of
the functions on `G` which are invariant under left translation by `H`, with `G` acting by right
translation. We denote it by `O(G/H)`.

By Frobenius reciprocity and the tensor identity, an `H`-equivariant map `p : W → M` between
representations of `G` gives a `G`-equivariant map `W → M ⊗ O(G/H)`, which recovers `p` on
evaluation at the identity of `G`. Suppose now that `O(G/H)` is finite projective over `R`, as for a
subgroup with finite locally free quotient. Contraction with the dual turns the map into a
`G`-equivariant map `W ⊗ O(G/H)^∨ → M`. Its value at `w ⊗ ev`, with `ev` the evaluation at the
identity, is `p w`. So it is surjective if `p` is.

If the functions invariant under left translation by `H` are also invariant under right translation,
then `H` acts trivially on `O(G/H)`. This is the case for a normal subgroup; see
`TauCeti.Algebra.AlgebraicGroup.Representation.Normal.InducedTrivial`. If `H` is the trivial group,
then `O(G/H)` is the regular representation of `G`.

## Main definitions

* `TauCeti.Comodule.inducedTrivial`: the comodule `O(G/H)`.
* `TauCeti.Comodule.inducedTrivialEval`: evaluation at the identity, as a functional on `O(G/H)`.
* `TauCeti.Comodule.trivialToInducedTrivial`: the inclusion of the constant functions into `O(G/H)`.
* `TauCeti.Comodule.tensorInducedTrivialLift`: the morphism `W → M ⊗ O(G/H)`.
* `TauCeti.Comodule.tensorDualInducedTrivialDesc`: the morphism `W ⊗ O(G/H)^∨ → M`.
* `TauCeti.Comodule.selfToInducedTrivial`: the morphism from the regular comodule to the comodule
  induced from the trivial group.

## Main results

* `TauCeti.Comodule.one_tmul_mem_inducedTrivial_iff_mem_leftWeightSubcomodule`: the elements of the
  induced comodule are the functions of trivial left weight.
* `TauCeti.Comodule.eq_tensorInducedTrivialLift_iff`: the morphism `W → M ⊗ O(G/H)` is the unique
  one which recovers `p` on evaluation at the identity of `G`.
* `TauCeti.Comodule.tensorInducedTrivialLift_id_apply`: the lift `M → M ⊗ O(G/H)` of the identity
  sends `m` to `m ⊗ 1`.
* `TauCeti.Comodule.tensorDualInducedTrivialDesc_surjective`: the morphism `W ⊗ O(G/H)^∨ → M` is
  surjective if `p` is.
* `TauCeti.Comodule.fixedSubcomodule_corestrict_inducedTrivial_eq_top`: a criterion for `H` to act
  trivially on `O(G/H)`.
* `TauCeti.Comodule.selfToInducedTrivial_bijective`: induction from the trivial group gives the
  regular comodule.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3, I.3.4 and I.3.6.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w x y

noncomputable section

attribute [local instance] cofree

section Bialgebra

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- The comodule `O(G/H)` induced from the trivial comodule `R` along a morphism `f : C → D` of
bialgebras. As a submodule of `R ⊗ C`, it consists of the tensors `1 ⊗ c` with
`∑ f c₁ ⊗ c₂ = 1 ⊗ c` (`TauCeti.Comodule.one_tmul_mem_inducedTrivial_iff`). -/
abbrev inducedTrivial : Subcomodule R C (R ⊗[R] C) :=
  letI : Comodule R D R := trivial
  induced f.toCoalgHom R

/-- Evaluation at the identity (`TauCeti.Comodule.inducedEval`), as a linear functional on the
comodule induced from the trivial one. It sends `1 ⊗ c` to the counit of `c`. -/
abbrev inducedTrivialEval : Module.Dual R (inducedTrivial f) :=
  letI : Comodule R D R := trivial
  letI := Corestrict (M := inducedTrivial f) f.toCoalgHom
  (inducedEval f.toCoalgHom (M := R)).toLinearMap

/-- The tensor `1 ⊗ c` lies in the comodule induced from the trivial one exactly when
`∑ f c₁ ⊗ c₂ = 1 ⊗ c`: the function `c` is invariant under left translation by the subgroup. -/
theorem one_tmul_mem_inducedTrivial_iff {c : C} :
    (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔
      (f.toCoalgHom : C →ₗ[R] D).rTensor C (Coalgebra.comul c) = (1 : D) ⊗ₜ[R] c :=
  -- The trivial coaction is by definition the one attached to the group-like element `1`.
  (one_tmul_mem_induced_groupLike_iff f.toCoalgHom (1 : GroupLike R D)).trans
    (GroupLike.mem_leftWeightSubcomodule.trans (by rw [GroupLike.val_one]))

/-- The tensor `1 ⊗ c` lies in the comodule induced from the trivial comodule exactly when `c` has
the trivial left weight, that is, the weight of the group-like element `1`. -/
theorem one_tmul_mem_inducedTrivial_iff_mem_leftWeightSubcomodule {c : C} :
    (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔
      c ∈ (1 : GroupLike R D).leftWeightSubcomodule f.toCoalgHom :=
  -- The trivial coaction is by definition the one attached to the group-like element `1`.
  one_tmul_mem_induced_groupLike_iff f.toCoalgHom (1 : GroupLike R D)

/-- The inclusion `r ↦ r ⊗ 1` of the constant functions, as a morphism from the trivial comodule to
the comodule `O(G/H)` induced from the trivial one. -/
def trivialToInducedTrivial :
    letI : Comodule R C R := trivial
    Hom R C R (inducedTrivial f) :=
  letI : Comodule R C R := trivial
  (inducedGroupLikeInv f.toCoalgHom 1).comp
    (Hom.trivialToRegular.codRestrict _ fun r ↦ by
      rw [Hom.trivialToRegular_apply, Algebra.algebraMap_eq_smul_one]
      exact SMulMemClass.smul_mem r (GroupLike.one_mem_leftWeightSubcomodule f))

/-- The inclusion of the constant functions sends `r` to `r ⊗ 1`. -/
@[simp]
theorem coe_trivialToInducedTrivial_apply (r : R) :
    letI : Comodule R C R := trivial
    (trivialToInducedTrivial f r : R ⊗[R] C) = r ⊗ₜ[R] 1 := by
  let : Comodule R C R := trivial
  simp [trivialToInducedTrivial, Hom.comp_apply, coe_inducedGroupLikeInv_apply,
    Hom.codRestrict_apply, Hom.trivialToRegular_apply, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul']

/-- Suppose that every function on the group which is invariant under left translation by the
subgroup is also invariant under right translation, as is the case for a normal subgroup. Then the
subgroup acts trivially on the comodule induced from the trivial one. -/
theorem fixedSubcomodule_corestrict_inducedTrivial_eq_top [Module.Flat R D]
    (h : ∀ c : C, (f.toCoalgHom : C →ₗ[R] D).rTensor C (Coalgebra.comul c) = (1 : D) ⊗ₜ[R] c →
      (f.toCoalgHom : C →ₗ[R] D).lTensor C (Coalgebra.comul c) = c ⊗ₜ[R] (1 : D)) :
    letI := Corestrict (M := inducedTrivial f) f.toCoalgHom
    fixedSubcomodule R D (inducedTrivial f) = ⊤ := by
  let _ := Corestrict (M := inducedTrivial f) f.toCoalgHom
  refine fixedSubcomodule_eq_top_iff.mpr fun t ↦ ?_
  -- Write `t = 1 ⊗ c`, and compare the two sides in `(R ⊗ C) ⊗ D`.
  obtain ⟨c, hc⟩ : ∃ c : C, (t : R ⊗[R] C) = 1 ⊗ₜ[R] c :=
    ⟨TensorProduct.lid R C t, by rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]⟩
  have hfc := h c ((one_tmul_mem_inducedTrivial_iff f).mp (hc ▸ t.property))
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := D)
    (SMulMemClass.subtype (inducedTrivial f)) Subtype.val_injective ?_
  have key : (SMulMemClass.subtype (inducedTrivial f)).rTensor D (coact (R := R) (C := D) t) =
      (TensorProduct.assoc R R C D).symm
        (1 ⊗ₜ[R] (f.toCoalgHom : C →ₗ[R] D).lTensor C (Coalgebra.comul c)) :=
    calc
      _ = (f.toCoalgHom : C →ₗ[R] D).lTensor (R ⊗[R] C)
          ((SMulMemClass.subtype (inducedTrivial f)).rTensor C (coact (R := R) (C := C) t)) := by
        simp [LinearMap.rTensor_def, LinearMap.lTensor_def, TensorProduct.map_map]
      _ = (f.toCoalgHom : C →ₗ[R] D).lTensor (R ⊗[R] C)
          ((TensorProduct.assoc R R C C).symm (1 ⊗ₜ[R] Coalgebra.comul c)) := by
        rw [Subcomodule.subtype_rTensor_coact, hc, cofree_coact_tmul]
      _ = _ := by simp [LinearMap.lTensor_tensor]
  rw [key, hfc, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, SMulMemClass.subtype_apply,
    hc]

variable (R C) in
/-- The morphism `c ↦ 1 ⊗ c` from the regular comodule to the comodule induced from the trivial
comodule of the trivial group. It is `TauCeti.Comodule.inducedGroupLikeInv` for the group-like
element `1`, for which every function has weight `1`. -/
def selfToInducedTrivial : Hom R C C (inducedTrivial (Bialgebra.counitBialgHom R C)) :=
  (inducedGroupLikeInv (Bialgebra.counitBialgHom R C).toCoalgHom 1).comp
    ((Hom.id R C C).codRestrict _ fun c ↦ by
      rw [Hom.id_apply]
      exact GroupLike.mem_leftWeightSubcomodule.mpr (Coalgebra.rTensor_counit_comul c))

/-- The morphism from the regular comodule sends `c` to `1 ⊗ c`. -/
@[simp]
theorem coe_selfToInducedTrivial_apply (c : C) :
    (selfToInducedTrivial R C c : R ⊗[R] C) = 1 ⊗ₜ[R] c := by
  rw [selfToInducedTrivial, Hom.comp_apply, coe_inducedGroupLikeInv_apply, Hom.codRestrict_apply,
    Hom.id_apply]

variable (R C) in
/-- **Induction from the trivial group.** The comodule induced from the trivial comodule of the
trivial group is the regular comodule. -/
theorem selfToInducedTrivial_bijective : Function.Bijective (selfToInducedTrivial R C) := by
  refine (inducedGroupLikeInv_bijective (Bialgebra.counitBialgHom R C).toCoalgHom 1).comp
    ⟨fun c c' h ↦ ?_, fun c ↦ ⟨c, Subtype.ext (Hom.codRestrict_apply ..)⟩⟩
  simpa only [Hom.coe_toLinearMap, Hom.codRestrict_apply, Hom.id_apply] using
    congrArg Subtype.val h

/-- If `C` is finite over `R`, then so is the comodule induced from the trivial group. -/
instance finite_inducedTrivial_counitBialgHom [Module.Finite R C] :
    Module.Finite R (inducedTrivial (Bialgebra.counitBialgHom R C)) :=
  .of_surjective (selfToInducedTrivial R C).toLinearMap (selfToInducedTrivial_bijective R C).2

/-- If `C` is projective over `R`, then so is the comodule induced from the trivial group. -/
instance projective_inducedTrivial_counitBialgHom [Module.Projective R C] :
    Module.Projective R (inducedTrivial (Bialgebra.counitBialgHom R C)) :=
  .of_equiv (.ofBijective (selfToInducedTrivial R C).toLinearMap
    (selfToInducedTrivial_bijective R C))

end Bialgebra

section Hopf

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [HopfAlgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R C M] [Module.Flat R M]
variable {W : Type y} [AddCommMonoid W] [Module R W] [Comodule R C W]

attribute [local instance] tensor

/-- Let `p : W → M` be a morphism of the corestrictions of two `C`-comodules along `f`. This is the
morphism `W → M ⊗ O(G/H)` of `C`-comodules which corresponds to `p` under Frobenius reciprocity and
the tensor identity `M ⊗ Ind_f R ≃ Ind_f (M ⊗ R)`. -/
def tensorInducedTrivialLift
    (p : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Hom R D W M) :
    Hom R C W (M ⊗[R] inducedTrivial f) :=
  letI : Comodule R D R := trivial
  letI := Corestrict (M := W) f.toCoalgHom
  letI := Corestrict (M := M) f.toCoalgHom
  Hom.comp ((tensorInducedHom f M R).inverse (tensorInducedHom_bijective f))
    (inducedLift f.toCoalgHom (Hom.comp (Hom.ridSymm R D M) p))

/-- Evaluation at the identity on the second factor recovers `p` from `tensorInducedTrivialLift`. -/
@[simp]
theorem rid_lTensor_tensorInducedTrivialLift
    (p : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Hom R D W M) (w : W) :
    letI := Corestrict (M := W) f.toCoalgHom
    letI := Corestrict (M := M) f.toCoalgHom
    TensorProduct.rid R M ((inducedTrivialEval f).lTensor M (tensorInducedTrivialLift f p w)) =
      p w := by
  let : Comodule R D R := trivial
  let := Corestrict (M := W) f.toCoalgHom
  let := Corestrict (M := M) f.toCoalgHom
  let := Corestrict (M := induced f.toCoalgHom R) f.toCoalgHom
  let := Corestrict (M := induced f.toCoalgHom (M ⊗[R] R)) f.toCoalgHom
  -- The tensor identity carries the lift to the lift given by Frobenius reciprocity.
  have h₁ : tensorInducedHom f M R (tensorInducedTrivialLift f p w) =
      inducedLift f.toCoalgHom (Hom.comp (Hom.ridSymm R D M) p) w := by
    rw [tensorInducedTrivialLift, Hom.comp_apply, Hom.apply_inverse_apply]
  have h₂ := inducedEval_tensorInducedHom f (tensorInducedTrivialLift f p w)
  have h₃ := congrArg (fun g ↦ g w)
    ((inducedEquiv f.toCoalgHom).apply_symm_apply (Hom.comp (Hom.ridSymm R D M) p))
  rw [inducedEquiv_symm_apply, inducedEquiv_apply, Hom.comp_apply, corestrictHom_apply] at h₃
  rw [h₁, h₃] at h₂
  rw [← h₂, Hom.comp_apply, Hom.ridSymm_apply, TensorProduct.rid_tmul, one_smul]

/-- **Uniqueness of the lift.** A morphism `g : W → M ⊗ O(G/H)` of `C`-comodules is the lift of `p`
exactly when evaluation at the identity on the second factor recovers `p` from it. -/
theorem eq_tensorInducedTrivialLift_iff
    (p : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Hom R D W M) (g : Hom R C W (M ⊗[R] inducedTrivial f)) :
    letI := Corestrict (M := W) f.toCoalgHom
    letI := Corestrict (M := M) f.toCoalgHom
    g = tensorInducedTrivialLift f p ↔
      ∀ w, TensorProduct.rid R M ((inducedTrivialEval f).lTensor M (g w)) = p w := by
  let : Comodule R D R := trivial
  let := Corestrict (M := W) f.toCoalgHom
  let := Corestrict (M := M) f.toCoalgHom
  let := Corestrict (M := induced f.toCoalgHom R) f.toCoalgHom
  let := Corestrict (M := induced f.toCoalgHom (M ⊗[R] R)) f.toCoalgHom
  refine ⟨fun h w ↦ h ▸ rid_lTensor_tensorInducedTrivialLift f p w, fun h ↦ ?_⟩
  -- By the tensor identity and Frobenius reciprocity, it suffices to compare evaluations.
  have hcomp : Hom.comp (tensorInducedHom f M R) g =
      Hom.comp (tensorInducedHom f M R) (tensorInducedTrivialLift f p) := by
    refine (inducedEquiv f.toCoalgHom).injective (Hom.ext fun w ↦ ?_)
    rw [inducedEquiv_apply, inducedEquiv_apply, Hom.comp_apply, Hom.comp_apply,
      corestrictHom_apply, corestrictHom_apply, Hom.comp_apply, Hom.comp_apply,
      inducedEval_tensorInducedHom, inducedEval_tensorInducedHom]
    exact (TensorProduct.rid R M).injective
      ((h w).trans (rid_lTensor_tensorInducedTrivialLift f p w).symm)
  exact Hom.ext fun w ↦ (tensorInducedHom_bijective f).injective (DFunLike.congr_fun hcomp w)

/-- The morphism `M → M ⊗ O(G/H)` which corresponds to the identity of `M` sends `m` to `m ⊗ 1`,
where `1` is the constant function. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the identity in categorical form.
@[simp↓]
theorem tensorInducedTrivialLift_id_apply (m : M) :
    letI := Corestrict (M := M) f.toCoalgHom
    letI : Comodule R C R := trivial
    tensorInducedTrivialLift f (Hom.id R D M) m = m ⊗ₜ[R] trivialToInducedTrivial f 1 := by
  let := Corestrict (M := M) f.toCoalgHom
  let : Comodule R C R := trivial
  let g : Hom R C M (M ⊗[R] inducedTrivial f) :=
    (Hom.tensorMap (Hom.id R C M) (trivialToInducedTrivial f)).comp (Hom.ridSymm R C M)
  have hg (m : M) : g m = m ⊗ₜ[R] trivialToInducedTrivial f 1 := by
    rw [Hom.comp_apply, Hom.ridSymm_apply, Hom.tensorMap_tmul, Hom.id_apply]
  rw [← (eq_tensorInducedTrivialLift_iff f (Hom.id R D M) g).mpr fun m ↦ by
    rw [hg, Hom.id_apply]; simp, hg]

/-- The morphism `M → M ⊗ O(G/H)`, `m ↦ m ⊗ 1`, is injective: evaluation at the identity on the
second factor recovers `m`. -/
theorem tensorInducedTrivialLift_id_injective :
    letI := Corestrict (M := M) f.toCoalgHom
    Function.Injective (tensorInducedTrivialLift f (Hom.id R D M)) := by
  let := Corestrict (M := M) f.toCoalgHom
  exact Function.LeftInverse.injective (g := TensorProduct.rid R M ∘
    (inducedTrivialEval f).lTensor M) (rid_lTensor_tensorInducedTrivialLift f (Hom.id R D M))

end Hopf

section CommHopf

variable {R : Type u} [CommRing R] {C : Type v} [CommSemiring C] [HopfAlgebra R C]
  [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable [Module.Finite R (inducedTrivial f)] [Module.Projective R (inducedTrivial f)]
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R C M] [Module.Flat R M]
variable {W : Type y} [AddCommMonoid W] [Module R W] [Comodule R C W]

attribute [local instance] tensor dual

/-- Let `p : W → M` be a morphism of the corestrictions of two `C`-comodules along `f`, and suppose
that `O(G/H)` is finite projective over `R`. This is the morphism `W ⊗ O(G/H)^∨ → M` of
`C`-comodules obtained from `tensorInducedTrivialLift` by contraction with the dual. -/
def tensorDualInducedTrivialDesc
    (p : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Hom R D W M) :
    Hom R C (W ⊗[R] Module.Dual R (inducedTrivial f)) M :=
  (Hom.lTensorContractRight R C (inducedTrivial f) M).comp
    (Hom.tensorMap (tensorInducedTrivialLift f p) (Hom.id R C _))

/-- The morphism `W ⊗ O(G/H)^∨ → M` sends `w ⊗ φ` to the contraction of the lift of `w` with `φ`. -/
theorem tensorDualInducedTrivialDesc_tmul
    (p : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Hom R D W M) (w : W) (φ : Module.Dual R (inducedTrivial f)) :
    tensorDualInducedTrivialDesc f p (w ⊗ₜ[R] φ) =
      TensorProduct.rid R M (φ.lTensor M (tensorInducedTrivialLift f p w)) := by
  rw [tensorDualInducedTrivialDesc, Hom.comp_apply, Hom.tensorMap_tmul, Hom.id_apply]
  induction tensorInducedTrivialLift f p w with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul m t => simp

/-- The morphism `W ⊗ O(G/H)^∨ → M` sends `w ⊗ ev` to `p w`, with `ev` the evaluation at the
identity. -/
@[simp]
theorem tensorDualInducedTrivialDesc_tmul_eval
    (p : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Hom R D W M) (w : W) :
    letI := Corestrict (M := W) f.toCoalgHom
    letI := Corestrict (M := M) f.toCoalgHom
    tensorDualInducedTrivialDesc f p (w ⊗ₜ[R] inducedTrivialEval f) = p w := by
  rw [tensorDualInducedTrivialDesc_tmul, rid_lTensor_tensorInducedTrivialLift]

/-- If `p` is surjective, then so is the morphism `W ⊗ O(G/H)^∨ → M`. -/
theorem tensorDualInducedTrivialDesc_surjective
    (p : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Hom R D W M)
    (hp : letI := Corestrict (M := W) f.toCoalgHom; letI := Corestrict (M := M) f.toCoalgHom
      Function.Surjective p) :
    Function.Surjective (tensorDualInducedTrivialDesc f p) := fun m ↦
  let ⟨w, hw⟩ := hp m
  ⟨w ⊗ₜ[R] inducedTrivialEval f, (tensorDualInducedTrivialDesc_tmul_eval f p w).trans hw⟩

end CommHopf

end

end TauCeti.Comodule
