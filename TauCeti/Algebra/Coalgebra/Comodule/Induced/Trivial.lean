/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.TensorIdentity
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Inverse
import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular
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

If `H` is a normal subgroup, then the functions invariant under left and under right translation by
`H` are the same, and `H` acts trivially on `O(G/H)`. If `H` is the trivial group, then `O(G/H)` is
the regular representation of `G`.

## Main definitions

* `TauCeti.Comodule.inducedTrivial`: the comodule `O(G/H)`.
* `TauCeti.Comodule.inducedTrivialEval`: evaluation at the identity, as a functional on `O(G/H)`.
* `TauCeti.Comodule.tensorInducedTrivialLift`: the morphism `W → M ⊗ O(G/H)`.
* `TauCeti.Comodule.tensorDualInducedTrivialDesc`: the morphism `W ⊗ O(G/H)^∨ → M`.
* `TauCeti.Comodule.selfToInducedTrivial`: the morphism from the regular comodule to the comodule
  induced from the trivial group.

## Main results

* `TauCeti.Comodule.eq_tensorInducedTrivialLift_iff`: the morphism `W → M ⊗ O(G/H)` is the unique
  one which recovers `p` on evaluation at the identity of `G`.
* `TauCeti.Comodule.tensorDualInducedTrivialDesc_surjective`: the morphism `W ⊗ O(G/H)^∨ → M` is
  surjective if `p` is.
* `TauCeti.HopfIdeal.IsNormal.fixedSubcomodule_corestrict_inducedTrivial_eq_top`: a normal subgroup
  `H` acts trivially on `O(G/H)`.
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

/-- Evaluation at the identity, as a linear functional on the comodule induced from the trivial
one. It sends `1 ⊗ c` to the counit of `c`. -/
def inducedTrivialEval : Module.Dual R (inducedTrivial f) :=
  cofreeCounit R C R ∘ₗ SMulMemClass.subtype (inducedTrivial f)

/-- Evaluation at the identity is the counit projection of the cofree comodule. -/
@[simp]
theorem inducedTrivialEval_apply (t : inducedTrivial f) :
    inducedTrivialEval f t = cofreeCounit R C R (t : R ⊗[R] C) :=
  (rfl)

/-- The tensor `1 ⊗ c` lies in the comodule induced from the trivial one exactly when
`∑ f c₁ ⊗ c₂ = 1 ⊗ c`: the function `c` is invariant under left translation by the subgroup. -/
theorem one_tmul_mem_inducedTrivial_iff {c : C} :
    (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔
      (f.toCoalgHom : C →ₗ[R] D).rTensor C (Coalgebra.comul c) = (1 : D) ⊗ₜ[R] c :=
  -- The trivial coaction is by definition the one attached to the group-like element `1`.
  (one_tmul_mem_induced_groupLike_iff f.toCoalgHom (1 : GroupLike R D)).trans
    (GroupLike.mem_leftWeightSubcomodule.trans (by rw [GroupLike.val_one]))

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
comodule of the trivial group. -/
def selfToInducedTrivial : Hom R C C (inducedTrivial (Bialgebra.counitBialgHom R C)) :=
  letI := Corestrict (M := C) (Bialgebra.counitBialgHom R C).toCoalgHom
  letI : Comodule R R R := trivial
  inducedLift _ (Hom.ofFixed (fixedSubcomodule_base_eq_top R C) Coalgebra.counit fun _ ↦ by
    rw [fixedSubcomodule_base_eq_top]
    exact Subcomodule.mem_top _)

/-- The morphism from the regular comodule sends `c` to `1 ⊗ c`. -/
@[simp]
theorem coe_selfToInducedTrivial_apply (c : C) :
    (selfToInducedTrivial R C c : R ⊗[R] C) = 1 ⊗ₜ[R] c := by
  let _ := Corestrict (M := C) (Bialgebra.counitBialgHom R C).toCoalgHom
  let _ : Comodule R R R := trivial
  rw [selfToInducedTrivial, coe_inducedLift_apply, Hom.ofFixed_toLinearMap, instSelf_coact,
    Coalgebra.rTensor_counit_comul]

variable (R C) in
/-- **Induction from the trivial group.** The comodule induced from the trivial comodule of the
trivial group is the regular comodule. -/
theorem selfToInducedTrivial_bijective : Function.Bijective (selfToInducedTrivial R C) := by
  refine ⟨fun c c' h ↦ ?_, fun t ↦ ⟨TensorProduct.lid R C t, Subtype.ext ?_⟩⟩
  · simpa using congrArg (fun t ↦ TensorProduct.lid R C (Subtype.val t)) h
  · rw [coe_selfToInducedTrivial_apply, ← TensorProduct.lid_symm_apply,
      LinearEquiv.symm_apply_apply]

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

section Normal

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [HopfAlgebra R C] [Module.Flat R C]

/-- **A normal subgroup acts trivially on the functions on the quotient.** If `I` is a normal Hopf
ideal of `C` with flat quotient, then the comodule induced from the trivial `C ⧸ I`-comodule has
trivial coaction of `C ⧸ I`. -/
theorem _root_.TauCeti.HopfIdeal.IsNormal.fixedSubcomodule_corestrict_inducedTrivial_eq_top
    {I : HopfIdeal R C} (hI : I.IsNormal) [Module.Flat R (C ⧸ I.toIdeal)] :
    letI := Corestrict (M := inducedTrivial (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal))
      (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom
    fixedSubcomodule R (C ⧸ I.toIdeal)
      (inducedTrivial (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) = ⊤ := by
  let q := Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal
  refine Comodule.fixedSubcomodule_corestrict_inducedTrivial_eq_top q fun c hc ↦ ?_
  have hmem (x : C) : x ∈ (1 : GroupLike R (C ⧸ I.toIdeal)).rightWeightSubcomodule q ↔
      x ∈ I.coinvariants := by
    have hq : (q : C →ₐ[R] C ⧸ I.toIdeal) = Ideal.Quotient.mkₐ R I.toIdeal :=
      AlgHom.ext fun a ↦ Bialgebra.Quotient.mkBialgHom_apply (R := R) I.toIdeal a
    rw [GroupLike.mem_rightWeightSubcomodule_iff_map_comul, HopfIdeal.mem_coinvariants_iff,
      GroupLike.val_one, hq]
  have h₁ : HopfAlgebra.antipode R c ∈ I.coinvariants := by
    rw [← hmem, GroupLike.antipode_mem_rightWeightSubcomodule_iff, inv_one,
      GroupLike.mem_leftWeightSubcomodule, GroupLike.val_one]
    exact hc
  have h₂ := HopfIdeal.IsNormal.antipode_mem_coinvariants (H := .of R C) (I := I) hI h₁
  rw [TauCeti.HopfAlgebra.antipode_antipode, ← hmem, GroupLike.mem_rightWeightSubcomodule,
    GroupLike.val_one] at h₂
  exact h₂

end Normal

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
  rw [h₁, h₃, inducedEval_toLinearMap] at h₂
  rw [inducedTrivialEval, ← h₂, Hom.comp_apply, Hom.ridSymm_apply, TensorProduct.rid_tmul, one_smul]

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
      inducedEval_tensorInducedHom, inducedEval_tensorInducedHom, inducedEval_toLinearMap]
    exact (TensorProduct.rid R M).injective
      ((h w).trans (rid_lTensor_tensorInducedTrivialLift f p w).symm)
  exact Hom.ext fun w ↦ (tensorInducedHom_bijective f).injective (DFunLike.congr_fun hcomp w)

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
