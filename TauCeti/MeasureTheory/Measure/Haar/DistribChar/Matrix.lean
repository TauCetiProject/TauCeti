/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct
import Mathlib.MeasureTheory.Integral.Marginal

/-!
# The Haar character of the general linear group

Let `A` be a locally compact second countable topological ring. The group `GL ι A`
acts on the column vectors `ι → A` by `Matrix.mulVec`, so it has a distributive Haar character
`distribHaarChar (ι → A) : GL ι A →* ℝ≥0`, the factor by which `g` scales additive Haar measure
on `ι → A`. This file computes it on diagonal matrices, on transvections over a commutative
ring, on the matrices over a compact open subring, and on all invertible matrices over a field
`K`:

`distribHaarChar (ι → K) g = distribHaarChar K (det g)`,

that is, `g` scales Haar measure on `Kⁿ` by the factor by which multiplication by `det g` scales
Haar measure on `K`. Over a nonarchimedean local field this factor is the normalized absolute
value `|det g|_K` (`MeasureTheory.distribHaarChar_eq_normalizedAbsoluteValue_det`). This is the
local computation behind the scaling of Haar measure on `𝔸ⁿ` by `GL_n` over the adeles of a
number field, through the module of the determinant.

The proof follows Mathlib's computation for Lebesgue measure on `ι → ℝ`
(`Real.volume_preserving_transvectionStruct`, `Real.map_matrix_volume_pi_eq_smul_volume_pi`): a
transvection preserves every product of copies of an additively invariant measure, by applying
Fubini's theorem along the sheared coordinate; a diagonal matrix acts coordinatewise, so its
character is given by `MeasureTheory.distribHaarChar_pi`; and over a field every invertible matrix
is a product of these
(`Matrix.diagonal_transvection_induction_of_det_ne_zero`).

## Main results

* `MeasureTheory.measurePreserving_fromBlocks_mulVec`: a block diagonal matrix preserves the
  product of copies of a σ-finite measure when its blocks do.
* `MeasureTheory.measurePreserving_transvection_mulVec`: a transvection preserves the product
  `Measure.pi fun _ ↦ μ` of copies of an additively invariant σ-finite measure `μ`.
* `MeasureTheory.distribHaarChar_transvection`: a transvection has Haar character one.
* `MeasureTheory.distribHaarChar_map_subtype`: a matrix in `GL_ι(R)`, for a compact open subring
  `R`, has Haar character one.
* `MeasureTheory.measurePreserving_map_subtype_mulVec`: a matrix in `GL_ι(R)`, for a compact open
  subring `R`, preserves every additive Haar measure on `ι → A`.
* `MeasureTheory.distribHaarChar_diagGL`: the diagonal matrix with unit entries `d i` scales Haar
  measure by `∏ i, distribHaarChar A (d i)`.
* `MeasureTheory.distribHaarChar_eq_distribHaarChar_det`: over a locally compact second countable
  field, the Haar character of `g ∈ GL ι K` on `ι → K` is the Haar character of `det g` on `K`.
* `MeasureTheory.distribHaarChar_pi_eq_prod_map_evalRingHom`: over a finite product of rings,
  the Haar character of `g` is the product of those of its components.
* `MeasureTheory.distribHaarChar_kroneckerHom`: over a field, `(g, h)` scales Haar measure on
  `m × b` matrices by `|det g| ^ #b * |det h| ^ #m`.
* `MeasureTheory.distribHaarChar_pi_kroneckerHom`: over a finite product of fields, `(g, h)`
  scales Haar measure on `m × b` matrices by `∏ w, |det g_w|_w ^ #b * |det h_w|_w ^ #m`.

## References

* A. Weil, *Basic Number Theory*, Chapter I, §2 (the module of an automorphism of a
  finite-dimensional vector space over a locally compact field is the module of its
  determinant).
* grh-lean takes the same reduction to the determinant over the finite adeles in
  `New.map_mulVec_haar_finAdele` (`src/Lib/Adelic/Adeles/IdeleModulus.lean`;
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); no code of
  that file is used here.
* `measurePreserving_map_subtype_mulVec` is the change of variables by an integral frame in the
  computation of the terms along a line on standard data, which the source carries out through
  the Kronecker form of the frame of one composite splitting:
  `New.Exchange.exists_lineTerm_localDatum` in `src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean). The statement and proof here are new.
-/

public section

open Matrix Set
open scoped NNReal ENNReal Pointwise

namespace MeasureTheory

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Block diagonal matrices preserve product measures -/

/-- **Block diagonal matrices preserve product measures.** If multiplication by `M` and by `N`
preserves the product measures `Measure.pi fun _ ↦ μ`, then so does multiplication by the block
diagonal matrix `fromBlocks M 0 0 N`. The blocks need not be square. -/
theorem measurePreserving_fromBlocks_mulVec {m n p q A : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [NonUnitalNonAssocSemiring A] [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {M : Matrix m n A} {N : Matrix p q A}
    (hM : MeasurePreserving (M *ᵥ ·) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (hN : MeasurePreserving (N *ᵥ ·) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ)) :
    MeasurePreserving (fromBlocks M 0 0 N *ᵥ ·) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  have h_eq : (fromBlocks M 0 0 N *ᵥ ·) = (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ A).symm ∘
      Prod.map (M *ᵥ ·) (N *ᵥ ·) ∘ MeasurableEquiv.sumPiEquivProdPi fun _ ↦ A := by
    ext w (i | i) <;> simp [fromBlocks_mulVec, MeasurableEquiv.coe_sumPiEquivProdPi,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, Function.comp_def]
  rw [h_eq]
  exact (measurePreserving_sumPiEquivProdPi_symm fun _ ↦ μ).comp
    ((hM.prod hN).comp (measurePreserving_sumPiEquivProdPi fun _ ↦ μ))

/-! ### Transvections preserve product measures -/

section Transvection

variable [CommRing A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableMul A]

/-- **Transvections preserve product measures.** For an additively invariant σ-finite measure
`μ` on a commutative ring `A`, the transvection adding `c` times the `j`-th coordinate to the
`i`-th one preserves the product measure `Measure.pi fun _ ↦ μ` on `ι → A`. This generalizes
Mathlib's `Real.volume_preserving_transvectionStruct`, whose proof it follows. -/
theorem measurePreserving_transvection_mulVec (μ : Measure A) [μ.IsAddLeftInvariant]
    [SigmaFinite μ] {i j : ι} (hij : i ≠ j) (c : A) :
    MeasurePreserving (transvection i j c *ᵥ ·) (Measure.pi fun _ : ι ↦ μ)
      (Measure.pi fun _ : ι ↦ μ) := by
  -- The transvection adds `c` times the `j`-th coordinate to the `i`-th one.
  have hT : (transvection i j c *ᵥ · : (ι → A) → ι → A) =
      fun v ↦ Function.update v i (v i + c * v j) :=
    funext fun v ↦ by rw [← TauCeti.coe_transvectionUnit hij, TauCeti.transvectionUnit_mulVec]
  have ht : Measurable (transvection i j c *ᵥ · : (ι → A) → ι → A) := by
    rw [hT]
    fun_prop
  refine ⟨ht, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have h2s : MeasurableSet (univ.pi s) := .pi countable_univ fun i _ ↦ hs i
  simp_rw [← Measure.pi_pi, ← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht]
  -- By Fubini's theorem it suffices to integrate along the `i`-th coordinate, where the
  -- transvection is a translation.
  refine lintegral_eq_of_lmarginal_eq {i} ((measurable_one.indicator h2s).comp ht)
    (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  simp_rw [hT, Function.update_self, Function.update_of_ne hij.symm, Function.update_idem]
  exact lintegral_add_right_eq_self (fun xᵢ ↦ indicator (univ.pi s) 1 (Function.update x i xᵢ))
    (c * x j)

end Transvection

/-! ### The Haar character on transvections and diagonal matrices -/

section TransvectionCharacter

variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [SecondCountableTopology A]

/-- **Transvections have Haar character one.** The transvection adding `c` times the `j`-th
coordinate to the `i`-th one preserves additive Haar measure on `ι → A`. -/
@[simp]
theorem distribHaarChar_transvection {i j : ι} (hij : i ≠ j) (c : A) :
    distribHaarChar (ι → A) (GeneralLinearGroup.transvection i j hij c) = 1 := by
  borelize A
  let ν : Measure (ι → A) := Measure.pi fun _ ↦ Measure.addHaar
  obtain ⟨L⟩ : Nonempty (TopologicalSpace.PositiveCompacts (ι → A)) := inferInstance
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := ν)
    (Measure.measure_pos_of_nonempty_interior ν L.interior_nonempty).ne'
    L.isCompact.measure_lt_top.ne ?_
  -- The inverse transvection is a measure preserving homeomorphism.
  let e := (Homeomorph.smul (TauCeti.transvectionUnit hij (-c) : GL ι A) :
    (ι → A) ≃ₜ (ι → A)).toMeasurableEquiv
  have he : MeasurePreserving e ν ν := by
    convert measurePreserving_transvection_mulVec Measure.addHaar hij (-c) using 1
    ext x : 1
    simp [e, Units.smul_def]
  rw [← TauCeti.transvectionUnit_eq_transvection, ← Set.preimage_smul_inv,
    TauCeti.transvectionUnit_inv, ENNReal.coe_one, one_mul]
  exact he.measure_preimage_equiv _

end TransvectionCharacter

/-! ### Matrices over a compact open subring -/

section Subring

variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]

/-- **Matrices over a compact open subring have Haar character one.** If `R` is a compact open
subring of `A`, every `V ∈ GL_ι(R)` preserves additive Haar measure on `ι → A`: it maps the
lattice `R^ι`, of positive finite measure, onto itself. -/
@[simp]
theorem distribHaarChar_map_subtype {R : Subring A} (hR : IsCompact (R : Set A))
    (hRo : IsOpen (R : Set A)) (V : GL ι R) :
    distribHaarChar (ι → A) (GeneralLinearGroup.map R.subtype V) = 1 := by
  borelize (ι → A)
  let K : Set (ι → A) := univ.pi fun _ ↦ (R : Set A)
  have hK : GeneralLinearGroup.map R.subtype V • K = K := by
    ext v
    rw [mem_smul_set_iff_inv_smul_mem, ← map_inv, Units.smul_def, smul_eq_mulVec]
    simpa [K] using GeneralLinearGroup.forall_map_subtype_mulVec_mem_iff V⁻¹ (v := v)
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := Measure.addHaar) (s := K)
    ((isOpen_set_pi finite_univ fun _ _ ↦ hRo).measure_ne_zero _ ⟨0, by simp⟩)
    (isCompact_univ_pi fun _ ↦ hR).measure_lt_top.ne ?_
  rw [hK, ENNReal.coe_one, one_mul]

omit [LocallyCompactSpace A] in
/-- **Matrices over a compact open subring preserve Haar measure.** If `R` is a compact open
subring of a σ-compact ring `A` and `ν` is an additive Haar measure on `ι → A`, every
`V ∈ GL_ι(R)` preserves `ν`. For instance, when `A` is also second countable (so the product
σ-algebra on `ι → A` is Borel), `ν` can be the product `Measure.pi fun _ ↦ μ` of copies of an
additive Haar measure `μ` on `A`. -/
theorem measurePreserving_map_subtype_mulVec [SigmaCompactSpace A] [MeasurableSpace (ι → A)]
    [BorelSpace (ι → A)] {R : Subring A} (hR : IsCompact (R : Set A)) (hRo : IsOpen (R : Set A))
    (ν : Measure (ι → A)) [ν.IsAddHaarMeasure] (V : GL ι R) :
    MeasurePreserving ((GeneralLinearGroup.map R.subtype V : Matrix ι ι A) *ᵥ ·) ν ν := by
  have : LocallyCompactSpace A := hR.locallyCompactSpace_of_mem_nhds_of_addGroup
    (hRo.mem_nhds R.zero_mem)
  have h := Measure.measurePreserving_smul_of_distribHaarChar_eq_one (μ := ν)
    (distribHaarChar_map_subtype hR hRo V)
  simpa only [Units.smul_def, smul_eq_mulVec] using h

end Subring

section Diagonal

variable [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [SecondCountableTopology A]

/-- **The Haar character of a diagonal matrix.** The diagonal matrix with unit entries `d i`
scales additive Haar measure on `ι → A` by the product of the factors by which the `d i` scale
additive Haar measure on `A`. -/
@[simp]
theorem distribHaarChar_diagGL (d : ι → Aˣ) :
    distribHaarChar (ι → A) (GeneralLinearGroup.diagonal d) = ∏ i, distribHaarChar A (d i) := by
  let eval (i : ι) : (ι → Aˣ) →* Aˣ := Pi.evalMonoidHom (fun _ : ι ↦ Aˣ) i
  let action (i : ι) : DistribMulAction (ι → Aˣ) A :=
    DistribMulAction.compHom A (eval i)
  have action_cont (i : ι) : let := action i; ContinuousConstSMul (ι → Aˣ) A := by
    let := action i
    exact ⟨fun g ↦ continuous_const_smul (eval i g)⟩
  -- Lean cannot infer the coordinate-action family from the constant fiber type.
  let : DistribMulAction (ι → Aˣ) (ι → A) := by
    apply (config := { allowSynthFailures := true }) Pi.distribMulAction
    exact action
  let : ContinuousConstSMul (ι → Aˣ) (ι → A) :=
    ⟨fun g ↦ continuous_pi fun i ↦ (continuous_apply i).const_smul (eval i g)⟩
  let coordChar (i : ι) : ℝ≥0 :=
    let := action i
    let := action_cont i
    distribHaarChar A d
  calc
    distribHaarChar (ι → A) (GeneralLinearGroup.diagonal d) = distribHaarChar (ι → A) d := by
      refine (ContinuousAddEquiv.refl (ι → A)).distribHaarChar_eq _ _ fun x ↦ ?_
      funext i
      simp only [ContinuousAddEquiv.refl_apply, Pi.smul_apply, MulAction.compHom_smul_def,
        eval, Pi.evalMonoidHom_apply, Units.smul_def, GeneralLinearGroup.coe_diagonal_apply,
            smul_eq_mulVec,
        Matrix.mulVec_diagonal, smul_eq_mul]
    _ = ∏ i, coordChar i := by
      apply (config := { allowSynthFailures := true }) distribHaarChar_pi
    _ = ∏ i, distribHaarChar A (d i) :=
      Finset.prod_congr rfl fun i _ ↦ distribHaarChar_compHom (A := A) (eval i) d

end Diagonal

/-! ### The Haar character over a field -/

section Field

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
  [SecondCountableTopology K]

/-- **The Haar character of `GL_n` is that of the determinant.** Over a locally compact second
countable field `K`, an invertible matrix `g` scales additive Haar measure on `ι → K` by the
factor by which multiplication by `det g` scales additive Haar measure on `K`. -/
theorem distribHaarChar_eq_distribHaarChar_det (g : GL ι K) :
    distribHaarChar (ι → K) g = distribHaarChar K (GeneralLinearGroup.det g) := by
  -- Every invertible matrix is a product of diagonal matrices and transvections.
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M ↦ ∀ g : GL ι K, (g : Matrix ι ι K) = M →
      distribHaarChar (ι → K) g = distribHaarChar K (GeneralLinearGroup.det g))
    g ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero (fun D hD g hg ↦ ?_) (fun t g hg ↦ ?_)
    (fun M N hM hN hPM hPN g hg ↦ ?_) g rfl
  · have hD' : ∀ i, D i ≠ 0 := by
      simpa [det_diagonal, Finset.prod_ne_zero_iff] using hD
    have hg' : g = GeneralLinearGroup.diagonal fun i ↦ Units.mk0 (D i) (hD' i) :=
        Units.ext (by simp [hg])
    have hdet : GeneralLinearGroup.det g = ∏ i, Units.mk0 (D i) (hD' i) :=
      Units.ext (by simp [hg, det_diagonal])
    rw [hdet, map_prod, hg', distribHaarChar_diagGL]
  · obtain ⟨i, j, hij, c⟩ := t
    have hg' : g = GeneralLinearGroup.transvection i j hij c :=
      Units.ext (by rw [hg, TransvectionStruct.toMatrix_mk, GeneralLinearGroup.val_transvection])
    rw [hg', distribHaarChar_transvection, ← TauCeti.transvectionUnit_eq_transvection,
      TauCeti.det_transvectionUnit, map_one]
  · have hg' : g = GeneralLinearGroup.mkOfDetNeZero M hM * GeneralLinearGroup.mkOfDetNeZero N hN :=
      Units.ext (by rw [hg, Units.val_mul, GeneralLinearGroup.val_mkOfDetNeZero,
        GeneralLinearGroup.val_mkOfDetNeZero])
    rw [hg', map_mul, map_mul, map_mul, hPM _ (GeneralLinearGroup.val_mkOfDetNeZero M hM),
      hPN _ (GeneralLinearGroup.val_mkOfDetNeZero N hN)]

/-- The map `y ↦ g y hᵀ` on the `m × b` matrices over a locally compact second countable field
`K`, for invertible `g` and `h`, scales Haar measure by `|det g| ^ #b * |det h| ^ #m`, where `|·|`
is the Haar character of `K`. -/
theorem distribHaarChar_kroneckerHom {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    [DecidableEq b] (g : GL m K) (h : GL b K) :
    distribHaarChar (m × b → K) (GeneralLinearGroup.kroneckerHom (g, h)) =
      distribHaarChar K (GeneralLinearGroup.det g) ^ Fintype.card b *
        distribHaarChar K (GeneralLinearGroup.det h) ^ Fintype.card m := by
  rw [distribHaarChar_eq_distribHaarChar_det, GeneralLinearGroup.det_kroneckerHom, map_mul,
    map_pow, map_pow]

end Field

/-! ### Finite products of rings -/

/-- The Haar character of an invertible matrix `g` over a finite product `∏ w, K w` of rings is the
product of the Haar characters of its components. -/
theorem distribHaarChar_pi_eq_prod_map_evalRingHom {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {K : κ → Type*} [∀ w, CommRing (K w)] [∀ w, TopologicalSpace (K w)]
    [∀ w, IsTopologicalRing (K w)] [∀ w, LocallyCompactSpace (K w)]
    [∀ w, SecondCountableTopology (K w)] (g : GL ι (∀ w, K w)) :
    distribHaarChar (ι → ∀ w, K w) g =
      ∏ w, distribHaarChar (ι → K w) (GeneralLinearGroup.map (Pi.evalRingHom K w) g) := by
  let ev (w : κ) : GL ι (∀ w, K w) →* GL ι (K w) := GeneralLinearGroup.map (Pi.evalRingHom K w)
  let action (w : κ) : DistribMulAction (GL ι (∀ w, K w)) (ι → K w) :=
    DistribMulAction.compHom _ (ev w)
  have action_cont (w : κ) : ContinuousConstSMul (GL ι (∀ w, K w)) (ι → K w) :=
    ⟨fun g ↦ continuous_const_smul (ev w g)⟩
  let e : (ι → ∀ w, K w) ≃ₜ+ (∀ w, ι → K w) :=
    { toEquiv := Equiv.piComm (fun (_ : ι) (w : κ) ↦ K w)
      map_add' _ _ := rfl
      continuous_toFun := continuous_pi fun w ↦ continuous_pi fun i ↦
        (continuous_apply w).comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun w ↦
        (continuous_apply i).comp (continuous_apply w) }
  calc
    distribHaarChar (ι → ∀ w, K w) g = distribHaarChar (∀ w, ι → K w) g := by
      refine e.distribHaarChar_eq _ _ fun x ↦ ?_
      ext w i
      simp only [e, Units.smul_def, Matrix.smul_eq_mulVec]
      -- The action on `ι → K w` is that of `ev w g` (`DistribMulAction.compHom`), whose matrix
      -- is `(g : Matrix ι ι (∀ w, K w)).map (Pi.evalRingHom K w)`; both unfold by definition.
      exact (Pi.evalRingHom K w).map_mulVec (g : Matrix ι ι (∀ w, K w)) x i
    _ = ∏ w, distribHaarChar (ι → K w) (ev w g) := by
      rw [distribHaarChar_pi]
      exact Finset.prod_congr rfl fun w _ ↦ distribHaarChar_compHom (ev w) g

/-- The map `y ↦ g y hᵀ` on the `m × b` matrices over a finite product `∏ w, K w` of fields, for
invertible `g` and `h`, scales Haar measure by `∏ w, |det g_w|_w ^ #b * |det h_w|_w ^ #m`, where
`|·|_w` is the Haar character of `K w`. -/
theorem distribHaarChar_pi_kroneckerHom {κ m b : Type*} [Fintype κ] [Fintype m] [DecidableEq m]
    [Fintype b] [DecidableEq b] {K : κ → Type*} [∀ w, Field (K w)] [∀ w, TopologicalSpace (K w)]
    [∀ w, IsTopologicalRing (K w)] [∀ w, LocallyCompactSpace (K w)]
    [∀ w, SecondCountableTopology (K w)] (g : GL m (∀ w, K w)) (h : GL b (∀ w, K w)) :
    distribHaarChar (m × b → ∀ w, K w) (GeneralLinearGroup.kroneckerHom (g, h)) =
      ∏ w, distribHaarChar (K w)
          (Units.map (Pi.evalRingHom K w : (∀ w, K w) →* K w) (GeneralLinearGroup.det g)) ^
            Fintype.card b *
        distribHaarChar (K w)
          (Units.map (Pi.evalRingHom K w : (∀ w, K w) →* K w) (GeneralLinearGroup.det h)) ^
            Fintype.card m := by
  rw [distribHaarChar_pi_eq_prod_map_evalRingHom]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_kroneckerHom, distribHaarChar_kroneckerHom,
    GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]

end MeasureTheory
