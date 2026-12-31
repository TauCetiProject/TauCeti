/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Parahoric

/-!
# Split Hecke operators on algebraic modular forms at class representatives

Let `V` be a hermitian space with an adelic frame, `Γ_{V,f}` its finite rational points, `J` a
subgroup of `G_f` and `c` a family of representatives of the classes `Γ_{V,f} \ G_f / J`. Every
point `g ∈ G_f` factors, not uniquely, as `g = γ_f · c(y) · η`, with `γ` a rational point, `y` the
class of `g` and `η ∈ J` (`TauCeti.FramedHermitianSpace.classRationalPart`), and a form `φ` of
level `(J, 1)` (that is, `J`-invariant with trivial character) has `φ(g) = ρ(γ_∞) φ(c(y))`.

At a split place `w`, write `T_{w,j}` for the Hecke operator of
`GL_n(𝒪_w) η_j GL_n(𝒪_w)`, `η_j = diag(π 1_j, 1_{n-j})` for a uniformizer `π`. An **edge**
`(x, b)` is a class `x` and a member `b` of a coset system `t` of this double coset chosen for
`x`; its point is `c(x) · ι_w(t(b))`. The **origin** of the edge is the class of that point, and
a chosen factorisation of the point gives a **rational part** `γ_{x,b}` and a **level part**
`η_{x,b} ∈ J`.
If `J` contains `K_w = ι_w(GL_n(𝒪_w))`, then for a form `φ` of level `(J, 1)`,
`(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`, with `γ_{x,b}` acting in the weight.

If moreover `c(x)` is integral at `w`, the parahoric cosets `b` of `GL_n(𝒪_w)` with integral
representatives `β_b` give the coset system `t(b) = c(x)_w⁻¹ β_b η_j`: the point of `(x, b)` is
`c(x)` with its component at `w` replaced by `β_b η_j` (and the component at `conj w`
accordingly). If `J` and the representative `c(origin(x, b))` are integral at `w`, then
`(γ_{x,b})_w⁻¹ β_b η_j` is integral at `w`, that is `γ_{x,b}⁻¹ = h η_j⁻¹ β_b⁻¹` at `w` with
`h ∈ GL_n(𝒪_w)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.splitEdgeOrigin`,
  `TauCeti.FramedHermitianSpace.splitEdgeRationalPart`,
  `TauCeti.FramedHermitianSpace.splitEdgeLevelPart`: the origin and chosen rational and level
  parts of an edge, characterised by `splitEdgeOrigin_def`, `splitEdgeRationalPart_def`,
  `splitEdgeLevelPart_def` and `rep_mul_ofSplitPlace_eq`.
* `TauCeti.FramedHermitianSpace.splitEdgeOriginChange`: the change of basis `h ∈ GL_n(𝒪_w)` at the
  origin of an edge, characterised by `map_splitEdgeOriginChange`.

## Main results

* `TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum`: the Hecke operator at a
  representative is the sum over the edges into it, for any coset system.
* `TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum_parahoric`: the same sum
  over the parahoric cosets, with the points obtained by replacing the component at `w`.
* `TauCeti.FramedHermitianSpace.proj_splitEdgeRationalPart_inv_mul_mem`: the rational part of an
  edge differs from the component at `w` of its point by a matrix integral at `w`.
* `TauCeti.FramedHermitianSpace.proj_splitEdgeRationalPart_mem_of_ne`: the rational part of an
  edge is integral at every place other than `w` and `conj w` at which the level and the
  representatives are integral.
* `TauCeti.FramedHermitianSpace.map_splitEdgeOriginChange_mul_minusculeDiagLiftCompl_mul`,
  `TauCeti.FramedHermitianSpace.map_mul_minusculeDiagLift_mul_splitEdgeOriginChange_inv`: if the
  point of an edge is `g η_j` at `w` with `g ∈ GL_n(𝒪_w)`, then
  `π γ_{x,b}⁻¹ = h · diag(1_j, ϖ 1_{n-j}) · g⁻¹` and `γ_{x,b} = g · diag(ϖ 1_j, 1_{n-j}) · h⁻¹`
  at `w`, with `h` the change of basis at the origin.

## Attribution

The statements follow `New.Columns.HeckeEdges.heckeSplit_apply_rep` and the structure
`New.Columns.HeckeEdges` (with its fields `originBasisChange` and `rationalPart_inv`), and the
factorisation `hγ` of the rational part used in `New.Columns.smul_transpose_map_eq_letterMatrix`, in
`grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` of grh-lean (revision `72fead1`,
Copyright 2026 Anthropic, PBC, released under the Apache 2.0 license). The proofs here are
independent. There the representatives are integral at every place above a prime and the level is
contained in `K₀`; here only integrality at `w` is assumed.
-/

public section
noncomputable section

open IsDedekindDomain HeckeRing.GLn IsLocalRing Matrix NumberField Representation
  TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

namespace FramedHermitianSpace

/-! ### Edges of a split Hecke operator -/

section Edge

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  (J : Subgroup (finiteAdelicUnitaryGroup E ι))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι)
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  (x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (J : Set (finiteAdelicUnitaryGroup E ι))) {β : Type*} (t : β → GL ι (w.adicCompletion E))
  (b : β)

/-- The **origin** of the edge `(x, b)`: the class of its point `c(x) · ι_w(t(b))`. -/
def splitEdgeOrigin :
    DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (J : Set (finiteAdelicUnitaryGroup E ι)) :=
  DoubleCoset.mk V.finiteRationalPoints J (c x * ofSplitPlace E ι w hw (t b))

theorem splitEdgeOrigin_def : V.splitEdgeOrigin J c hw x t b =
    DoubleCoset.mk V.finiteRationalPoints J (c x * ofSplitPlace E ι w hw (t b)) :=
  (rfl)

/-- A chosen **rational part** `γ_{x,b}` of the edge `(x, b)`: the `classRationalPart` of its
point. -/
def splitEdgeRationalPart : unitaryGroupOf V.gram :=
  V.classRationalPart J hc (c x * ofSplitPlace E ι w hw (t b))

theorem splitEdgeRationalPart_def : V.splitEdgeRationalPart J c hc hw x t b =
    V.classRationalPart J hc (c x * ofSplitPlace E ι w hw (t b)) :=
  (rfl)

/-- A chosen **level part** `η_{x,b} ∈ J` of the edge `(x, b)`: the `classLevelPart` of its
point. -/
def splitEdgeLevelPart : J :=
  V.classLevelPart J hc (c x * ofSplitPlace E ι w hw (t b))

theorem splitEdgeLevelPart_def : V.splitEdgeLevelPart J c hc hw x t b =
    V.classLevelPart J hc (c x * ofSplitPlace E ι w hw (t b)) :=
  (rfl)

/-- The point of an edge is `γ_{x,b} · c(origin(x, b)) · η_{x,b}`. -/
theorem rep_mul_ofSplitPlace_eq :
    c x * ofSplitPlace E ι w hw (t b) =
      V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b) *
        c (V.splitEdgeOrigin J c hw x t b) * V.splitEdgeLevelPart J c hc hw x t b :=
  (V.finiteRationalEmbedding_classRationalPart_mul_rep_mul J hc _).symm

/-- **The rational part at `w`.** If `J` and the representative `c(origin(x, b))` of the origin are
integral at `w`, then `γ_{x,b}⁻¹ · c(x)_w · t(b)` is integral at `w`: the rational part of an edge
is the component at `w` of its point up to right multiplication by `GL_n(𝒪_w)`. For the coset
systems of `splitHeckeOperator_apply_rep_eq_finsum_parahoric`, `c(x)_w · t(b) = β_b η_j`. -/
theorem proj_splitEdgeRationalPart_inv_mul_mem
    (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E ι {w})
    (hJw : J ≤ integralOn E ι {w}) :
    (proj E ι w (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b)))⁻¹ *
        (proj E ι w (c x) * t b) ∈
      (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  rw [← proj_ofSplitPlace_self hw (t b), ← map_mul, V.rep_mul_ofSplitPlace_eq J c hc hw x t b,
    map_mul, map_mul, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (mem_integralOn_iff.mp hco w rfl)
    (mem_integralOn_iff.mp (hJw (V.splitEdgeLevelPart J c hc hw x t b).property) w rfl)

/-- **The rational part away from `w`.** If `J` and the representatives of the class `x` and of the
origin are integral at a place `v` other than `w` and its conjugate, then the rational part of the
edge `(x, b)` is integral at `v`: the point of the edge is `c(x)` there. -/
theorem proj_splitEdgeRationalPart_mem_of_ne {v : HeightOneSpectrum (𝓞 E)} (hvw : v ≠ w)
    (hvc : v ≠ w.conjPlace) (hcx : c x ∈ integralOn E ι {v})
    (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E ι {v})
    (hJv : J ≤ integralOn E ι {v}) :
    proj E ι v (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b)) ∈
      (GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers E).subtype).range := by
  have h := congrArg (proj E ι v) (V.rep_mul_ofSplitPlace_eq J c hc hw x t b)
  rw [map_mul, map_mul, map_mul, proj_ofSplitPlace_of_ne hw hvw hvc, mul_one, mul_assoc] at h
  rw [eq_mul_inv_of_mul_eq h.symm]
  exact mul_mem (mem_integralOn_iff.mp hcx v rfl) (inv_mem (mul_mem
    (mem_integralOn_iff.mp hco v rfl)
    (mem_integralOn_iff.mp (hJv (V.splitEdgeLevelPart J c hc hw x t b).property) v rfl)))

/-- The **change of basis at the origin** of the edge `(x, b)`, for a level `J` and a
representative `c(origin(x, b))` of the origin that are integral at `w`: the matrix in `GL_n(𝒪_w)`
by which the rational part of the edge differs from the component at `w` of its point. -/
def splitEdgeOriginChange (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E ι {w})
    (hJw : J ≤ integralOn E ι {w}) : GL ι (w.adicCompletionIntegers E) :=
  (MonoidHom.mem_range.mp (V.proj_splitEdgeRationalPart_inv_mul_mem J c hc hw x t b hco hJw)).choose

/-- The change of basis at the origin of the edge `(x, b)` is `γ_{x,b}⁻¹ · c(x)_w · t(b)`. -/
theorem map_splitEdgeOriginChange
    (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E ι {w})
    (hJw : J ≤ integralOn E ι {w}) :
    GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        (V.splitEdgeOriginChange J c hc hw x t b hco hJw) =
      (proj E ι w (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw x t b)))⁻¹ *
        (proj E ι w (c x) * t b) :=
  (MonoidHom.mem_range.mp
    (V.proj_splitEdgeRationalPart_inv_mul_mem J c hc hw x t b hco hJw)).choose_spec

end Edge

/-! ### The rational part of an edge at `w` -/

section EdgeFactorization

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {s : Fin n → ℤˣ}
  (V : FramedHermitianSpace E s) (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  (x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) {β : Type*}
  (t : β → GL (Fin n) (w.adicCompletion E)) (b : β)
  (hco : c (V.splitEdgeOrigin J c hw x t b) ∈ integralOn E (Fin n) {w})
  (hJw : J ≤ integralOn E (Fin n) {w}) {ϖ : w.adicCompletionIntegers E}
  {π : (w.adicCompletion E)ˣ}
  (hπ : algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E) ϖ = π)
  (j : ℕ) (g : GL (Fin n) (w.adicCompletionIntegers E))
  (ht : proj E (Fin n) w (c x) * t b =
    GeneralLinearGroup.map (algebraMap _ _) g * minusculeDiag π n j)

include hπ ht in
/-- **The inverse rational part of an edge at `w`, scaled by `π`.** If the point of the edge
`(x, b)` has component `g · η_j` at `w`, with `g ∈ GL_n(𝒪_w)` and `η_j = diag(π 1_j, 1_{n-j})`,
then `π γ_{x,b}⁻¹ = h · diag(1_j, ϖ 1_{n-j}) · g⁻¹` at `w`, with `h` the change of basis at the
origin of the edge: an integral factorisation with the complementary diagonal in the middle. -/
theorem map_splitEdgeOriginChange_mul_minusculeDiagLiftCompl_mul :
    ((V.splitEdgeOriginChange J c hc hw x t b hco hJw : Matrix (Fin n) (Fin n) _) *
        minusculeDiagLiftCompl ϖ n j *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E))).map
          (algebraMap _ (w.adicCompletion E)) =
      (π : w.adicCompletion E) • (↑(proj E (Fin n) w (V.finiteRationalEmbedding
        (V.splitEdgeRationalPart J c hc hw x t b)))⁻¹ : Matrix (Fin n) (Fin n) _) := by
  have hG := V.map_splitEdgeOriginChange J c hc hw x t b hco hJw
  rw [ht] at hG
  -- `η_j` times the image of the complementary diagonal is `π`.
  have hη' (M : Matrix (Fin n) (Fin n) (w.adicCompletion E)) :
      M * (minusculeDiag π n j : Matrix (Fin n) (Fin n) (w.adicCompletion E)) *
        (minusculeDiagLiftCompl ϖ n j).map (algebraMap _ _) = (π : w.adicCompletion E) • M := by
    rw [Matrix.mul_assoc, minusculeDiag_mul_map_minusculeDiagLiftCompl hπ, Matrix.mul_smul,
      Matrix.mul_one]
  rw [Matrix.map_mul, Matrix.map_mul, ← GeneralLinearGroup.val_map_apply,
    ← GeneralLinearGroup.val_map_apply, map_inv, hG]
  simp only [Units.val_mul, ← Matrix.mul_assoc, hη']
  rw [Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

include hπ ht in
/-- **The rational part of an edge at `w`.** If the point of the edge `(x, b)` has component
`g · η_j` at `w`, with `g ∈ GL_n(𝒪_w)`, then `γ_{x,b} = g · diag(ϖ 1_j, 1_{n-j}) · h⁻¹` at `w`,
with `h` the change of basis at the origin of the edge. -/
theorem map_mul_minusculeDiagLift_mul_splitEdgeOriginChange_inv :
    ((g : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E)) * minusculeDiagLift ϖ n j *
        (↑(V.splitEdgeOriginChange J c hc hw x t b hco hJw)⁻¹ :
          Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E))).map
          (algebraMap _ (w.adicCompletion E)) =
      (proj E (Fin n) w (V.finiteRationalEmbedding
        (V.splitEdgeRationalPart J c hc hw x t b)) : Matrix (Fin n) (Fin n) _) := by
  have hG := V.map_splitEdgeOriginChange J c hc hw x t b hco hJw
  rw [ht] at hG
  rw [Matrix.map_mul, Matrix.map_mul, ← GeneralLinearGroup.val_map_apply,
    map_minusculeDiagLift hπ, ← GeneralLinearGroup.val_map_apply, map_inv, hG, ← Units.val_mul,
    ← Units.val_mul]
  congr 1
  group

end EdgeFactorization

/-! ### The split Hecke operator at a class representative -/

section Hecke

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {A W : Type*} [CommSemiring A]
  [AddCommMonoid W] [Module A W] {n : ℕ} {s : Fin n → ℤˣ} (V : FramedHermitianSpace E s)
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) {β : Type*}
  (t : β → GL (Fin n) (w.adicCompletion E))

/-- **The split Hecke operator at a class representative.** Let `J` contain `K_w`, let `x` be a
class and let `t` be a coset system of `GL_n(𝒪_w) η_j GL_n(𝒪_w)`, `η_j = diag(π 1_j, 1_{n-j})`
for a uniformizer `π`. For a form `φ` of level `(J, 1)`,
`(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`. -/
theorem splitHeckeOperator_apply_rep_eq_finsum {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} {x : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))}
    (ht : Subgroup.IsCosetSystem
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (minusculeDiag π n j) t)
    (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ).val
        (c x) =
      ∑ᶠ b, V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hw x t b)
        (φ.val (c (V.splitEdgeOrigin J c hw x t b))) := by
  have hsph := weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw hJ
    (Submodule.mem_inf.mp (V.algebraicModularFormsOfLevel_def ρ ▸ hφ)).2
  obtain ⟨e, -⟩ := ht.exists_equiv (Subgroup.isCosetSystem_out_mul _ _ _)
  have : Fintype β := @Fintype.ofFinite _ (Finite.of_equiv _ e.symm)
  rw [splitHeckeOperator_apply_eq_finsum_of_isCosetSystem hw hϖ hπ ht hsph,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coe_coind_apply]
  exact V.apply_eq_coefficientRep_classRationalPart ρ J hc hφ _

/-- **The split Hecke operator at a class representative, over parahoric cosets.** Let `J`
contain `K_w`, let the representative `c(x)` be integral at `w`, let `π` be a uniformizer, and
let `β_b` be integral representatives of the cosets `b` of the two-block parahoric subgroup of
`GL_n(𝒪_w)`. The point of the edge `(x, b)`, for the coset system `t(b) = c(x)_w⁻¹ β_b η_j`, is
`c(x)` with its component at `w` replaced by `β_b η_j`
(`TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlace_self`), and for a form `φ` of level
`(J, 1)`, `(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`. -/
theorem splitHeckeOperator_apply_rep_eq_finsum_parahoric {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (g : GL (Fin n) (w.adicCompletionIntegers E) ⧸
      parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E)) →
        GL (Fin n) (w.adicCompletionIntegers E)) (hg : ∀ q, QuotientGroup.mk (g q) = q)
    {x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))} (hcw : c x ∈ integralOn E (Fin n) {w})
    (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ).val
        (c x) =
      ∑ᶠ b, V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hw x (fun b ↦
          (proj E (Fin n) w (c x))⁻¹ *
            (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) b)
        (φ.val (c (V.splitEdgeOrigin J c hw x (fun b ↦ (proj E (Fin n) w (c x))⁻¹ *
          (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) b))) := by
  refine V.splitHeckeOperator_apply_rep_eq_finsum ρ J c hc hw _ hϖ hπ ?_ hJ hφ
  -- Left translation by `c(x)_w⁻¹ ∈ GL_n(𝒪_w)` permutes the cosets of the double coset.
  have hd : (proj E (Fin n) w (c x))⁻¹ ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    inv_mem (mem_integralOn_iff.mp hcw w rfl)
  refine (Subgroup.isCosetSystem_congr_of_mem ?_).mp <|
    Subgroup.IsCosetSystem.mul_left_of_mem_normalizer (Subgroup.le_normalizer hd)
      (isCosetSystem_minusculeDiag_of_parahoric hϖ hπ hg)
  exact DoubleCoset.mem_doubleCoset.mpr ⟨_, hd, 1, one_mem _, (mul_one _).symm⟩

end Hecke

end FramedHermitianSpace

end TauCeti
