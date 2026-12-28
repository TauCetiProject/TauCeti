/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.AdjointInvolution
public import TauCeti.LinearAlgebra.End.Centralizer.BaseChange
public import TauCeti.LinearAlgebra.PELDatum.Rational

/-!
# The centralizer algebra of a rational PEL datum

For a rational PEL datum `(B, *, V, ψ, h)`, let `C = End_B(V)` be the algebra of `B`-linear
endomorphisms of `V`. We realize it as the centralizer in `Module.End ℚ V` of the action of `B`
(which `TauCeti.centralizerRangeLsmulAlgEquivEnd` identifies with `Module.End B V`). Since the
action of `b` has adjoint the action of `b*` for `ψ`, the `ψ`-adjoint of a `B`-linear endomorphism
is again `B`-linear, so the adjoint involution of the nondegenerate alternating form `ψ` restricts
to an involution `c ↦ c*` of `C`, characterized by `ψ (c* x) y = ψ x (c y)`
(`TauCeti.RationalPELDatum.centralizerInvolution`). This is Kottwitz's algebra with involution
`(C, *)`; Kottwitz describes the similitude group of the datum through it, as the group of
`c ∈ C` with `c* c` a nonzero rational scalar.

The complex action `h` commutes with the realified action of `B`, so each `h z` lies in the
centralizer of `B ⊗ ℝ` in `Module.End ℝ (ℝ ⊗[ℚ] V)`. Since taking centralizers commutes with
the base change from `ℚ` to `ℝ` (`Subalgebra.centralizerBaseChangeEquiv`), `h` takes values in
`C ⊗ ℝ` (`TauCeti.RationalPELDatum.hCentralizer`). Extending the involution of `C` to `C ⊗ ℝ`,
conjugate adjointness of `h` becomes `h (star z) = (h z)*`
(`TauCeti.RationalPELDatum.centralizerInvolutionReal_hCentralizer`), so `(C, *, h)` is the
datum in Kottwitz's formulation.

## Main definitions

* `TauCeti.RationalPELDatum.centralizerInvolution`: the involution of `C = End_B(V)` given by
  the `ψ`-adjoint, as an isomorphism of `ℚ`-algebras onto the opposite algebra.
* `TauCeti.RationalPELDatum.hCentralizer`: the complex action `h`, as an `ℝ`-algebra
  homomorphism `ℂ → ℝ ⊗[ℚ] C`.
* `TauCeti.RationalPELDatum.centralizerInvolutionReal`: the base change of the involution to
  `ℝ ⊗[ℚ] C`.

## Main results

* `TauCeti.RationalPELDatum.pairing_centralizerInvolution_apply` and
  `TauCeti.RationalPELDatum.eq_unop_centralizerInvolution_iff`: `c*` is the unique endomorphism
  with `ψ (c* x) y = ψ x (c y)`.
* `TauCeti.RationalPELDatum.eq_hCentralizer_iff`: `hCentralizer z` is the unique element of
  `ℝ ⊗[ℚ] C` acting on `ℝ ⊗[ℚ] V` as `h z`.
* `TauCeti.RationalPELDatum.centralizerInvolutionReal_hCentralizer`: `h (star z) = (h z)*`.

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

/-! ### The involution of the centralizer -/

/-- The `ψ`-adjoint of a `B`-linear endomorphism is `B`-linear. -/
private theorem leftAdjointOfNondegenerate_mem_centralizer [FiniteDimensional ℚ V]
    {c : Module.End ℚ V}
    (hc : c ∈ Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))) :
    D.pairing.leftAdjointOfNondegenerate D.nondegenerate c ∈
      Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)) := by
  refine LinearMap.BilinForm.leftAdjointOfNondegenerate_mem_centralizer D.nondegenerate ?_ hc
  rintro _ ⟨b, rfl⟩
  exact ⟨_, ⟨star b, rfl⟩, D.adjoint b⟩

/-- **The involution of the centralizer.** The adjoint involution of the pairing `ψ` restricts
to the algebra `C = End_B(V)` of `B`-linear endomorphisms, realized as the centralizer of the
action of `B`: `c*` is characterized by `ψ (c* x) y = ψ x (c y)`
(`TauCeti.RationalPELDatum.pairing_centralizerInvolution_apply`). It is bundled as an
isomorphism of `ℚ`-algebras from `C` onto its opposite. -/
def centralizerInvolution :
    Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)) ≃ₐ[ℚ]
      (Subalgebra.centralizer ℚ
        (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)))ᵐᵒᵖ :=
  haveI := D.finiteModule
  { toFun c := op ⟨_, D.leftAdjointOfNondegenerate_mem_centralizer c.property⟩
    invFun c := ⟨_, D.leftAdjointOfNondegenerate_mem_centralizer c.unop.property⟩
    left_inv c := Subtype.ext <|
      LinearMap.BilinForm.leftAdjointOfNondegenerate_leftAdjointOfNondegenerate D.nondegenerate
        (.inr D.isAlt) c
    right_inv c := unop_injective <| Subtype.ext <|
      LinearMap.BilinForm.leftAdjointOfNondegenerate_leftAdjointOfNondegenerate D.nondegenerate
        (.inr D.isAlt) c.unop
    map_mul' c c' := unop_injective <| Subtype.ext <|
      LinearMap.BilinForm.leftAdjointOfNondegenerate_mul D.nondegenerate c c'
    map_add' c c' := unop_injective <| Subtype.ext <|
      LinearMap.BilinForm.leftAdjointOfNondegenerate_add D.nondegenerate c c'
    map_smul' r c := unop_injective <| Subtype.ext <|
      LinearMap.BilinForm.leftAdjointOfNondegenerate_smul D.nondegenerate r c }

variable (c : Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)))

/-- **The defining property of the involution**: `ψ (c* x) y = ψ x (c y)`. -/
@[simp]
theorem pairing_centralizerInvolution_apply (x y : V) :
    D.pairing (((D.centralizerInvolution c).unop : Module.End ℚ V) x) y =
      D.pairing x ((c : Module.End ℚ V) y) :=
  have := D.finiteModule
  LinearMap.BilinForm.isAdjointPairLeftAdjointOfNondegenerate _ _ _ x y

/-- Since the pairing is alternating, the involution is also a right adjoint:
`ψ (c x) y = ψ x (c* y)`. -/
theorem pairing_apply_centralizerInvolution (x y : V) :
    D.pairing ((c : Module.End ℚ V) x) y =
      D.pairing x (((D.centralizerInvolution c).unop : Module.End ℚ V) y) :=
  have := D.finiteModule
  LinearMap.BilinForm.isAdjointPair_leftAdjointOfNondegenerate D.nondegenerate (.inr D.isAlt)
    _ x y

/-- The involution is the unique map with its defining property. -/
theorem eq_unop_centralizerInvolution_iff
    (c' : Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))) :
    c' = (D.centralizerInvolution c).unop ↔
      ∀ x y, D.pairing ((c' : Module.End ℚ V) x) y = D.pairing x ((c : Module.End ℚ V) y) := by
  have := D.finiteModule
  rw [← Subtype.coe_inj]
  exact LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate _ D.nondegenerate _ _ |>.symm

/-- The involution is involutive: `c** = c`. -/
@[simp]
theorem centralizerInvolution_unop_centralizerInvolution :
    D.centralizerInvolution (D.centralizerInvolution c).unop = op c :=
  D.centralizerInvolution.apply_symm_apply (op c)

/-- The inverse of the involution, read in the opposite algebra, is the involution itself. -/
@[simp]
theorem centralizerInvolution_symm_apply
    (c : (Subalgebra.centralizer ℚ
      (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)))ᵐᵒᵖ) :
    D.centralizerInvolution.symm c = (D.centralizerInvolution c.unop).unop :=
  (rfl)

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

/-- The base change `ℝ ⊗[ℚ] C` of the centralizer `C` of `B` is the centralizer of `B ⊗ ℝ`, by
`Subalgebra.centralizerBaseChangeEquiv` applied to a basis of the finite-dimensional space `V`. -/
private def centralizerRealEquiv :
    ℝ ⊗[ℚ] Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))
      ≃ₐ[ℝ] Subalgebra.centralizer ℝ (LinearMap.baseChange ℝ ''
        Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)) :=
  haveI := D.finiteModule
  Subalgebra.centralizerBaseChangeEquiv (Set.finite_range (Module.finBasis ℚ V)) fun _ hP _ ↦
    top_unique <| (Module.finBasis ℚ V).span_eq.symm.le.trans (Submodule.span_le.mpr hP)

private theorem coe_centralizerRealEquiv (t : ℝ ⊗[ℚ]
    Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))) :
    (D.centralizerRealEquiv t : Module.End ℝ (ℝ ⊗[ℚ] V)) =
      Subalgebra.centralizerBaseChange ℝ _ t := by
  rw [centralizerRealEquiv, Subalgebra.centralizerBaseChangeEquiv_apply]

/-- **The complex action takes values in `C ⊗ ℝ`.** The homomorphism `h` corestricted to the
centralizer of `B ⊗ ℝ`, read through the isomorphism of that centralizer with the base change
`ℝ ⊗[ℚ] C` of the centralizer `C = End_B(V)`. -/
def hCentralizer : ℂ →ₐ[ℝ] ℝ ⊗[ℚ]
    Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)) :=
  D.centralizerRealEquiv.symm.toAlgHom.comp (D.h.codRestrict _ D.h_mem_centralizer)

/-- **The defining property of `hCentralizer`**: the element `D.hCentralizer z` of `ℝ ⊗[ℚ] C`
acts on `ℝ ⊗[ℚ] V` as `h z`. -/
@[simp]
theorem centralizerBaseChange_hCentralizer (z : ℂ) :
    (Subalgebra.centralizerBaseChange ℝ _ (D.hCentralizer z) : Module.End ℝ (ℝ ⊗[ℚ] V)) =
      D.h z := by
  rw [← coe_centralizerRealEquiv, hCentralizer, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply, AlgHom.coe_codRestrict]

/-- `hCentralizer` is the unique homomorphism with its defining property: an element of
`ℝ ⊗[ℚ] C` is `D.hCentralizer z` exactly when it acts on `ℝ ⊗[ℚ] V` as `h z`. -/
theorem eq_hCentralizer_iff (z : ℂ) (t : ℝ ⊗[ℚ]
    Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))) :
    t = D.hCentralizer z ↔
      (Subalgebra.centralizerBaseChange ℝ _ t : Module.End ℝ (ℝ ⊗[ℚ] V)) = D.h z := by
  refine ⟨fun ht ↦ ht ▸ D.centralizerBaseChange_hCentralizer z, fun ht ↦ ?_⟩
  refine D.centralizerRealEquiv.injective (Subtype.ext ?_)
  rw [coe_centralizerRealEquiv, coe_centralizerRealEquiv, ht, centralizerBaseChange_hCentralizer]

/-! ### The involution of `C ⊗ ℝ` and complex conjugation -/

/-- **The involution of `C ⊗ ℝ`**, the base change `r ⊗ c ↦ r ⊗ c*` of the involution of `C`. -/
def centralizerInvolutionReal :
    ℝ ⊗[ℚ] Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))
      ≃ₐ[ℝ] (ℝ ⊗[ℚ]
        Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)))ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (AlgEquiv.toOpposite ℝ ℝ) D.centralizerInvolution).trans
    (Algebra.TensorProduct.opAlgEquiv ℚ ℝ ℝ _)

/-- The involution of `C ⊗ ℝ` on pure tensors: `(r ⊗ c)* = r ⊗ c*`. -/
@[simp]
theorem centralizerInvolutionReal_tmul (r : ℝ) :
    D.centralizerInvolutionReal (r ⊗ₜ c) = op (r ⊗ₜ (D.centralizerInvolution c).unop) := by
  simp [centralizerInvolutionReal]

/-- The involution of `C ⊗ ℝ` is involutive: `t** = t`. -/
@[simp]
theorem centralizerInvolutionReal_unop_centralizerInvolutionReal (t : ℝ ⊗[ℚ]
    Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V))) :
    D.centralizerInvolutionReal (D.centralizerInvolutionReal t).unop = op t := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, unop_add, ht, ht', op_add]
  | tmul r c => simp

/-- **The defining property of the involution of `C ⊗ ℝ`**: it is the adjoint for the real
pairing `ψ_ℝ`, `ψ_ℝ (t* u) w = ψ_ℝ u (t w)`, where `t ∈ ℝ ⊗[ℚ] C` acts on `ℝ ⊗[ℚ] V` through
`Subalgebra.centralizerBaseChange`. -/
theorem pairing_baseChange_centralizerInvolutionReal (t : ℝ ⊗[ℚ]
    Subalgebra.centralizer ℚ (Set.range (Algebra.lsmul ℚ ℚ V : B →ₐ[ℚ] Module.End ℚ V)))
    (u w : ℝ ⊗[ℚ] V) :
    D.pairing.baseChange ℝ ((Subalgebra.centralizerBaseChange ℝ _
        (D.centralizerInvolutionReal t).unop : Module.End ℝ (ℝ ⊗[ℚ] V)) u) w =
      D.pairing.baseChange ℝ u ((Subalgebra.centralizerBaseChange ℝ _ t :
        Module.End ℝ (ℝ ⊗[ℚ] V)) w) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    simp only [map_add, unop_add, Subalgebra.coe_add, LinearMap.add_apply, ht, ht']
  | tmul r c =>
    rw [centralizerInvolutionReal_tmul, unop_op, Subalgebra.coe_centralizerBaseChange_tmul,
      Subalgebra.coe_centralizerBaseChange_tmul]
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | tmul a x =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | tmul a' y => simp

/-- The real pairing separates points: positivity makes it nondegenerate on the left. -/
private theorem eq_of_forall_pairing_baseChange_eq {v v' : ℝ ⊗[ℚ] V}
    (h : ∀ w, D.pairing.baseChange ℝ v w = D.pairing.baseChange ℝ v' w) : v = v' := by
  by_contra hne
  have hpos := D.pos (v - v') (sub_ne_zero.mpr hne)
  rw [LinearMap.map_sub₂, h, sub_self] at hpos
  exact lt_irrefl _ hpos

/-- **Complex conjugation is the involution**: `h (star z) = (h z)*` in `C ⊗ ℝ`. -/
theorem centralizerInvolutionReal_hCentralizer (z : ℂ) :
    D.centralizerInvolutionReal (D.hCentralizer z) = op (D.hCentralizer (star z)) := by
  rw [← op_unop (D.centralizerInvolutionReal _), op_inj, eq_hCentralizer_iff]
  refine LinearMap.ext fun u ↦ D.eq_of_forall_pairing_baseChange_eq fun w ↦ ?_
  rw [pairing_baseChange_centralizerInvolutionReal, centralizerBaseChange_hCentralizer,
    D.h_adjoint, star_star]

end RationalPELDatum

end TauCeti
