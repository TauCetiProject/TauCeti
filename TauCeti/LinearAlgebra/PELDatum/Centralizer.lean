/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Opposite
public import TauCeti.LinearAlgebra.End.Centralizer.BaseChange
public import TauCeti.LinearAlgebra.PELDatum.Rational
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.End.Centralizer.Basic

/-!
# The centralizer algebra of a rational PEL datum

For a rational PEL datum `(B, *, V, ψ, h)`, let `C = End_B(V)` be the algebra of `B`-linear
endomorphisms of `V`. We realize it as the centralizer in `Module.End ℚ V` of the action of `B`
(`TauCeti.RationalPELDatum.centralizer`, which `TauCeti.centralizerRangeLsmulAlgEquivEnd`
identifies with `Module.End B V`). The pairing `ψ` is a nondegenerate alternating form, so a signed
hermitian space of sign `-1` (`TauCeti.RationalPELDatum.signedHermitianSpace`), and its adjoint
`TauCeti.signedHermitianAdjoint` is an involution of `Module.End ℚ V`. Since the action of `b` has
adjoint the action of `b*`, the adjoint of a `B`-linear endomorphism is again `B`-linear, so the
adjoint restricts to an involution `c ↦ c*` of `C`, characterized by `ψ (c* x) y = ψ x (c y)`
(`TauCeti.RationalPELDatum.centralizerInvolution`). This is Kottwitz's algebra with involution
`(C, *)`; Kottwitz describes the similitude group of the datum through it, as the group of
`c ∈ C` with `c* c` a nonzero rational scalar.

The complex action `h` commutes with the realified action of `B`, so each `h z` lies in the
centralizer of `B ⊗ ℝ` in `Module.End ℝ (ℝ ⊗[ℚ] V)`. Since taking centralizers commutes with
the base change from `ℚ` to `ℝ` (`Subalgebra.centralizerBaseChangeEquiv`), `h` takes values in
`C ⊗ ℝ` (`TauCeti.RationalPELDatum.hCentralizer`). The involution of `C` extends to `R ⊗[ℚ] C`
for every commutative `ℚ`-algebra `R`, as the adjoint for the base-changed pairing
(`TauCeti.RationalPELDatum.centralizerInvolutionBaseChange`, a case of `AlgEquiv.baseChangeOp`).
For `R = ℝ`, conjugate adjointness of `h` becomes `h (star z) = (h z)*`
(`TauCeti.RationalPELDatum.centralizerInvolutionBaseChange_hCentralizer`), so `(C, *, h)` is the
datum in Kottwitz's formulation.

## Main definitions

* `TauCeti.RationalPELDatum.signedHermitianSpace`: the pairing `ψ`, as a signed hermitian space of
  sign `-1`.
* `TauCeti.RationalPELDatum.centralizer`: the algebra `C = End_B(V)`, as the centralizer of the
  action of `B` in `Module.End ℚ V`.
* `TauCeti.RationalPELDatum.centralizerInvolution`: the involution of `C = End_B(V)` given by
  the `ψ`-adjoint, as an isomorphism of `ℚ`-algebras onto the opposite algebra.
* `TauCeti.RationalPELDatum.hCentralizer`: the complex action `h`, as an `ℝ`-algebra
  homomorphism `ℂ → ℝ ⊗[ℚ] C`.
* `TauCeti.RationalPELDatum.centralizerInvolutionBaseChange`: the base change of the involution
  to `R ⊗[ℚ] C`, for a commutative `ℚ`-algebra `R`.

## Main results

* `TauCeti.RationalPELDatum.pairing_centralizerInvolution_apply` and
  `TauCeti.RationalPELDatum.eq_unop_centralizerInvolution_iff`: `c*` is the unique endomorphism
  with `ψ (c* x) y = ψ x (c y)`.
* `TauCeti.RationalPELDatum.eq_hCentralizer_iff`: `hCentralizer z` is the unique element of
  `ℝ ⊗[ℚ] C` acting on `ℝ ⊗[ℚ] V` as `h z`.
* `TauCeti.RationalPELDatum.pairing_baseChange_centralizerInvolutionBaseChange` and
  `TauCeti.RationalPELDatum.eq_unop_centralizerInvolutionBaseChange_iff`: the involution of
  `R ⊗[ℚ] C` is the unique adjoint for the base-changed pairing.
* `TauCeti.RationalPELDatum.centralizerInvolutionBaseChange_hCentralizer`:
  `h (star z) = (h z)*`.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5, p. 389.
* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), §1.2.1.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

namespace RationalPELDatum

variable {B V : Type*} [Ring B] [StarRing B] [Algebra ℚ B] [AddCommGroup V] [Module ℚ V]
  [Module B V] (D : RationalPELDatum B V)

/-! ### The centralizer -/

variable (B V) in
/-- **The algebra `C = End_B(V)`** of `B`-linear endomorphisms of `V`, realized as the centralizer
in `Module.End ℚ V` of the action of `B`. An endomorphism lies in it exactly when it is `B`-linear
(`TauCeti.mem_centralizer_range_lsmul_iff`). -/
abbrev centralizer : Subalgebra ℚ (Module.End ℚ V) :=
  Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))

/-! ### The involution of the centralizer -/

/-- **The pairing as a signed hermitian space.** The nondegenerate alternating pairing `ψ` is a
nondegenerate `(-1)`-symmetric bilinear form. -/
def signedHermitianSpace : SignedHermitianSpace ℚ V (RingHom.id ℚ) (-1) where
  form := D.pairing
  form_swap v w := by rw [RingHom.id_apply, Units.neg_smul, one_smul, D.isAlt.neg_eq]
  separatingLeft := D.nondegenerate.1

/-- The form of `TauCeti.RationalPELDatum.signedHermitianSpace` is the pairing `ψ`. -/
@[simp]
theorem signedHermitianSpace_form : D.signedHermitianSpace.form = D.pairing :=
  (rfl)

/-- The `ψ`-adjoint of a `B`-linear endomorphism is `B`-linear. -/
private theorem signedHermitianAdjoint_mem_centralizer [FiniteDimensional ℚ V]
    {c : Module.End ℚ V} (hc : c ∈ centralizer B V) :
    signedHermitianAdjoint D.signedHermitianSpace c ∈ centralizer B V := by
  refine TauCeti.signedHermitianAdjoint_mem_centralizer _ ?_ hc
  rintro _ ⟨b, rfl⟩
  exact ⟨star b, (signedHermitianAdjoint_unique _ fun x y ↦ D.adjoint b x y).symm⟩

/-- **The involution of the centralizer.** The adjoint `TauCeti.signedHermitianAdjoint` of the
pairing `ψ` restricts to the algebra `C = End_B(V)` of `B`-linear endomorphisms: `c*` is
characterized by `ψ (c* x) y = ψ x (c y)`
(`TauCeti.RationalPELDatum.pairing_centralizerInvolution_apply`). It is bundled as an isomorphism
of `ℚ`-algebras from `C` onto its opposite. -/
def centralizerInvolution : centralizer B V ≃ₐ[ℚ] (centralizer B V)ᵐᵒᵖ :=
  haveI := D.finiteModule
  { toFun c := op ⟨_, D.signedHermitianAdjoint_mem_centralizer c.property⟩
    invFun c := ⟨_, D.signedHermitianAdjoint_mem_centralizer c.unop.property⟩
    left_inv c := Subtype.ext <|
      signedHermitianAdjoint_signedHermitianAdjoint D.signedHermitianSpace (c : Module.End ℚ V)
    right_inv c := unop_injective <| Subtype.ext <|
      signedHermitianAdjoint_signedHermitianAdjoint D.signedHermitianSpace
        (c.unop : Module.End ℚ V)
    map_mul' c c' := unop_injective <| Subtype.ext <|
      signedHermitianAdjoint_mul D.signedHermitianSpace (c : Module.End ℚ V) c'
    map_add' c c' := unop_injective <| Subtype.ext <|
      map_add (signedHermitianAdjoint D.signedHermitianSpace) (c : Module.End ℚ V) c'
    map_smul' r c := unop_injective <| Subtype.ext <|
      map_smul (signedHermitianAdjoint D.signedHermitianSpace) r (c : Module.End ℚ V) }

variable (c : centralizer B V)

/-- As an endomorphism of `V`, `c*` is the adjoint of `c` for the pairing `ψ`. -/
theorem coe_unop_centralizerInvolution [FiniteDimensional ℚ V] :
    ((D.centralizerInvolution c).unop : Module.End ℚ V) =
      signedHermitianAdjoint D.signedHermitianSpace c :=
  (rfl)

/-- **The defining property of the involution**: `ψ (c* x) y = ψ x (c y)`. -/
@[simp]
theorem pairing_centralizerInvolution_apply (x y : V) :
    D.pairing (((D.centralizerInvolution c).unop : Module.End ℚ V) x) y =
      D.pairing x ((c : Module.End ℚ V) y) := by
  have := D.finiteModule
  rw [coe_unop_centralizerInvolution, ← signedHermitianSpace_form]
  exact signedHermitianAdjoint_form_left D.signedHermitianSpace (c : Module.End ℚ V) x y

/-- Since the pairing is alternating, the involution is also a right adjoint:
`ψ (c x) y = ψ x (c* y)`. -/
theorem pairing_apply_centralizerInvolution (x y : V) :
    D.pairing ((c : Module.End ℚ V) x) y =
      D.pairing x (((D.centralizerInvolution c).unop : Module.End ℚ V) y) := by
  have := D.finiteModule
  rw [coe_unop_centralizerInvolution, ← signedHermitianSpace_form]
  exact (signedHermitianAdjoint_form_right D.signedHermitianSpace (c : Module.End ℚ V) x y).symm

/-- The involution is the unique map with its defining property. -/
theorem eq_unop_centralizerInvolution_iff (c' : centralizer B V) :
    c' = (D.centralizerInvolution c).unop ↔
      ∀ x y, D.pairing ((c' : Module.End ℚ V) x) y = D.pairing x ((c : Module.End ℚ V) y) := by
  have := D.finiteModule
  rw [← Subtype.coe_inj, coe_unop_centralizerInvolution,
    ← (signedHermitianAdjoint_involutive _).eq_iff, signedHermitianAdjoint_eq_iff,
    signedHermitianSpace_form]

/-- The inverse of the involution, read in the opposite algebra, is the involution itself. -/
@[simp]
theorem centralizerInvolution_symm_apply (c : (centralizer B V)ᵐᵒᵖ) :
    D.centralizerInvolution.symm c = (D.centralizerInvolution c.unop).unop :=
  (rfl)

/-- The involution is involutive: `c** = c`. -/
@[simp]
theorem centralizerInvolution_unop_centralizerInvolution :
    D.centralizerInvolution (D.centralizerInvolution c).unop = op c := by
  have h := D.centralizerInvolution.apply_symm_apply (op c)
  rwa [centralizerInvolution_symm_apply, unop_op] at h

/-! ### The complex action takes values in the real centralizer -/

/-- Each `h z` commutes with the realified action of `B`. -/
theorem h_mem_centralizer (z : ℂ) :
    D.h z ∈ Subalgebra.centralizer ℝ (LinearMap.baseChange ℝ ''
      Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  have hb : Algebra.lsmul ℚ ℚ V b = DistribSMul.toLinearMap ℚ V b := by ext; simp
  rw [hb, ← baseChangeToModuleEnd_apply ℚ ℝ B V b]
  exact (D.h_commute z b).eq.symm

/-- **The complex action takes values in `C ⊗ ℝ`.** The homomorphism `h` corestricted to the
centralizer of `B ⊗ ℝ`, read through the isomorphism of that centralizer with the base change
`ℝ ⊗[ℚ] C` of the centralizer `C = End_B(V)`
(`Subalgebra.centralizerBaseChangeEquivOfFinite`). -/
def hCentralizer : ℂ →ₐ[ℝ] ℝ ⊗[ℚ] centralizer B V :=
  haveI := D.finiteModule
  (Subalgebra.centralizerBaseChangeEquivOfFinite ℝ _).symm.toAlgHom.comp
    (D.h.codRestrict _ D.h_mem_centralizer)

/-- **The defining property of `hCentralizer`**: the element `D.hCentralizer z` of `ℝ ⊗[ℚ] C`
acts on `ℝ ⊗[ℚ] V` as `h z`. -/
@[simp]
theorem coe_centralizerBaseChange_hCentralizer (z : ℂ) :
    (Subalgebra.centralizerBaseChange ℝ _ (D.hCentralizer z) : Module.End ℝ (ℝ ⊗[ℚ] V)) =
      D.h z := by
  have := D.finiteModule
  rw [← Subalgebra.centralizerBaseChangeEquivOfFinite_apply, hCentralizer, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply, AlgHom.coe_codRestrict]

/-- `hCentralizer` is the unique homomorphism with its defining property: an element of
`ℝ ⊗[ℚ] C` is `D.hCentralizer z` exactly when it acts on `ℝ ⊗[ℚ] V` as `h z`. -/
theorem eq_hCentralizer_iff (z : ℂ) (t : ℝ ⊗[ℚ] centralizer B V) :
    t = D.hCentralizer z ↔
      (Subalgebra.centralizerBaseChange ℝ _ t : Module.End ℝ (ℝ ⊗[ℚ] V)) = D.h z := by
  have := D.finiteModule
  refine ⟨fun ht ↦ ht ▸ D.coe_centralizerBaseChange_hCentralizer z, fun ht ↦ ?_⟩
  refine Subalgebra.centralizerBaseChange_injective_of_finite (Subtype.ext ?_)
  rw [ht, coe_centralizerBaseChange_hCentralizer]

/-! ### The involution of `R ⊗[ℚ] C` and complex conjugation -/

section BaseChange

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **The involution of `R ⊗[ℚ] C`**, for a commutative `ℚ`-algebra `R`: the base change
`r ⊗ c ↦ r ⊗ c*` of the involution of `C`. -/
def centralizerInvolutionBaseChange :
    R ⊗[ℚ] centralizer B V ≃ₐ[R] (R ⊗[ℚ] centralizer B V)ᵐᵒᵖ :=
  D.centralizerInvolution.baseChangeOp R

/-- The involution of `R ⊗[ℚ] C` on pure tensors: `(r ⊗ c)* = r ⊗ c*`. -/
@[simp]
theorem centralizerInvolutionBaseChange_tmul (r : R) :
    D.centralizerInvolutionBaseChange R (r ⊗ₜ c) =
      op (r ⊗ₜ (D.centralizerInvolution c).unop) :=
  D.centralizerInvolution.baseChangeOp_tmul R r c

/-- The involution of `R ⊗[ℚ] C` is involutive: `t** = t`. -/
@[simp]
theorem centralizerInvolutionBaseChange_unop_centralizerInvolutionBaseChange
    (t : R ⊗[ℚ] centralizer B V) :
    D.centralizerInvolutionBaseChange R (D.centralizerInvolutionBaseChange R t).unop = op t :=
  AlgEquiv.baseChangeOp_unop_baseChangeOp R D.centralizerInvolution_unop_centralizerInvolution t

/-- The inverse of the involution of `R ⊗[ℚ] C`, read in the opposite algebra, is the involution
itself. -/
@[simp]
theorem centralizerInvolutionBaseChange_symm_apply (t : (R ⊗[ℚ] centralizer B V)ᵐᵒᵖ) :
    (D.centralizerInvolutionBaseChange R).symm t =
      (D.centralizerInvolutionBaseChange R t.unop).unop :=
  AlgEquiv.baseChangeOp_symm_apply R D.centralizerInvolution_unop_centralizerInvolution t

/-- **The defining property of the involution of `R ⊗[ℚ] C`**: it is the adjoint for the
base-changed pairing `ψ_R`, `ψ_R (t* u) w = ψ_R u (t w)`, where `t ∈ R ⊗[ℚ] C` acts on
`R ⊗[ℚ] V` through `Subalgebra.centralizerBaseChange`. -/
theorem pairing_baseChange_centralizerInvolutionBaseChange (t : R ⊗[ℚ] centralizer B V)
    (u w : R ⊗[ℚ] V) :
    D.pairing.baseChange R ((Subalgebra.centralizerBaseChange R _
        (D.centralizerInvolutionBaseChange R t).unop : Module.End R (R ⊗[ℚ] V)) u) w =
      D.pairing.baseChange R u ((Subalgebra.centralizerBaseChange R _ t :
        Module.End R (R ⊗[ℚ] V)) w) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    simp only [map_add, unop_add, Subalgebra.coe_add, LinearMap.add_apply, ht, ht']
  | tmul r c =>
    rw [centralizerInvolutionBaseChange_tmul, unop_op, Subalgebra.coe_centralizerBaseChange_tmul,
      Subalgebra.coe_centralizerBaseChange_tmul]
    have hc : LinearMap.IsAdjointPair D.pairing D.pairing
        ((D.centralizerInvolution c).unop : Module.End ℚ V) (c : Module.End ℚ V) :=
      D.pairing_centralizerInvolution_apply c
    exact (hc.baseChange (A := R)).smul r u w

/-- The involution of `R ⊗[ℚ] C` is the unique map with its defining property: an element `t'` of
`R ⊗[ℚ] C` is `t*` exactly when it is a left adjoint of `t` for the base-changed pairing. -/
theorem eq_unop_centralizerInvolutionBaseChange_iff (t t' : R ⊗[ℚ] centralizer B V) :
    t' = (D.centralizerInvolutionBaseChange R t).unop ↔
      ∀ u w, D.pairing.baseChange R
          ((Subalgebra.centralizerBaseChange R _ t' : Module.End R (R ⊗[ℚ] V)) u) w =
        D.pairing.baseChange R u
          ((Subalgebra.centralizerBaseChange R _ t : Module.End R (R ⊗[ℚ] V)) w) := by
  have := D.finiteModule
  refine ⟨fun ht ↦ ht ▸ D.pairing_baseChange_centralizerInvolutionBaseChange R t, fun ht ↦ ?_⟩
  refine Subalgebra.centralizerBaseChange_injective_of_finite (Subtype.ext ?_)
  exact (D.pairing.baseChange R).isAdjointPair_unique_of_nondegenerate
    (D.nondegenerate.baseChange R) _ _ _ ht
    (D.pairing_baseChange_centralizerInvolutionBaseChange R t)

end BaseChange

/-- **Complex conjugation is the involution**: `h (star z) = (h z)*` in `C ⊗ ℝ`. -/
@[simp]
theorem centralizerInvolutionBaseChange_hCentralizer (z : ℂ) :
    D.centralizerInvolutionBaseChange ℝ (D.hCentralizer z) = op (D.hCentralizer (star z)) := by
  rw [← op_unop (D.centralizerInvolutionBaseChange ℝ _), op_inj, eq_comm,
    eq_unop_centralizerInvolutionBaseChange_iff]
  intro u w
  rw [coe_centralizerBaseChange_hCentralizer, coe_centralizerBaseChange_hCentralizer,
    D.h_adjoint, star_star]

end RationalPELDatum

end TauCeti
