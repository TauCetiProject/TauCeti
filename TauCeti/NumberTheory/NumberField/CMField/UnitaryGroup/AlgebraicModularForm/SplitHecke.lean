/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Parahoric

/-!
# Split Hecke operators on algebraic modular forms at class representatives

Let `V` be a hermitian space with an adelic frame, `Γ_{V,f}` its finite rational points, `J` a
subgroup of `G_f` and `c` a family of representatives of the classes `Γ_{V,f} \ G_f / J`. Every
point `g ∈ G_f` factors as `g = γ_f · c(y) · η`, with `γ` a rational point, `y` the class of `g`
and `η ∈ J`. For a form `φ` of level `J` this gives `φ(g) = ρ(γ_∞) φ(c(y))`, by left invariance
under the rational points and right invariance under `J`.

At a split place `w`, write `T_{w,j}` for the Hecke operator of
`GL_n(𝒪_w) diag(π 1_j, 1_{n-j}) GL_n(𝒪_w)`. An **edge** `(x, b)` is a class `x` and a member `b`
of a coset system of this double coset; its point is `c(x) · ι_w(t_b)`. The **origin** of the edge
is the class of that point, and its factorisation gives the **rational part** `γ_{x,b}` and the
**level part** `η_{x,b} ∈ J`. If `J` contains `K_w = ι_w(GL_n(𝒪_w))`, then
`(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`, with `γ_{x,b}` acting in the weight. The
coset system may depend on the class `x`; the parahoric cosets of `GL_n(𝒪_w)` give one.

## Main definitions

* `TauCeti.FramedHermitianSpace.classRationalPart`, `TauCeti.FramedHermitianSpace.classLevelPart`:
  the factors `γ` and `η` of `g = γ_f · c(y) · η`.
* `TauCeti.FramedHermitianSpace.splitEdgeOrigin`,
  `TauCeti.FramedHermitianSpace.splitEdgeRationalPart`,
  `TauCeti.FramedHermitianSpace.splitEdgeLevelPart`: the origin, rational part and level part of
  an edge.

## Main results

* `TauCeti.FramedHermitianSpace.apply_eq_coefficientRep_classRationalPart`: `φ(g) = ρ(γ_∞) φ(c(y))`
  for forms of level `J`.
* `TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum`: the Hecke operator at a
  representative is the sum over the edges into it.
* `TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum_parahoric`: the same sum
  indexed by the parahoric cosets.

## Attribution

The statement follows `New.Columns.HeckeEdges.heckeSplit_apply_rep` and the structure
`New.Columns.HeckeEdges` in `grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` of grh-lean
(revision `72fead1`, Copyright 2026 Anthropic, PBC, released under the Apache 2.0 license).
There the point of an edge replaces the component at `w` of the representative by `β d`; here it
is the representative times `ι_w(t_b)`, for any coset system `t`.
-/

public section
noncomputable section

open IsDedekindDomain HeckeRing.GLn IsLocalRing Matrix NumberField Representation
  TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

namespace FramedHermitianSpace

section Class

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  (J : Subgroup (finiteAdelicUnitaryGroup E ι))
  {c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι}
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)

/-! ### The factorisation of a point through its class representative -/

include hc in
/-- Every point is a rational point, times the representative of its class, times an element of
`J`. -/
theorem exists_eq_finiteRationalEmbedding_mul_rep_mul (g : finiteAdelicUnitaryGroup E ι) :
    ∃ (γ : unitaryGroupOf V.gram) (η : J),
      V.finiteRationalEmbedding γ * c (DoubleCoset.mk V.finiteRationalPoints J g) * η = g := by
  obtain ⟨h, hh, k, hk, hg⟩ := DoubleCoset.eq.mp (hc (DoubleCoset.mk V.finiteRationalPoints J g))
  obtain ⟨γ, rfl⟩ := (V.finiteRationalPoints_def ▸ hh : h ∈ V.finiteRationalEmbedding.range)
  exact ⟨γ, ⟨k, hk⟩, hg.symm⟩

/-- The **rational part** `γ` of a point `g = γ_f · c(y) · η`, where `y` is the class of `g`,
`c(y)` its representative and `η ∈ J`. -/
def classRationalPart (g : finiteAdelicUnitaryGroup E ι) : unitaryGroupOf V.gram :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose

/-- The **level part** `η ∈ J` of a point `g = γ_f · c(y) · η`, where `y` is the class of `g`
and `c(y)` its representative. -/
def classLevelPart (g : finiteAdelicUnitaryGroup E ι) : J :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose_spec.choose

/-- A point is its rational part, times the representative of its class, times its level part. -/
theorem finiteRationalEmbedding_classRationalPart_mul_rep_mul (g : finiteAdelicUnitaryGroup E ι) :
    V.finiteRationalEmbedding (V.classRationalPart J hc g) *
        c (DoubleCoset.mk V.finiteRationalPoints J g) * V.classLevelPart J hc g = g :=
  (V.exists_eq_finiteRationalEmbedding_mul_rep_mul J hc g).choose_spec.choose_spec

/-- **A form at a point** is its value at the representative of the class of the point, acted on
by the rational part: `φ(g) = ρ(γ_∞) φ(c(y))` for `g = γ_f · c(y) · η` and `φ` of level `J`. -/
theorem apply_eq_coefficientRep_classRationalPart
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) (g : finiteAdelicUnitaryGroup E ι) :
    φ.val g = V.coefficientRep ρ (V.classRationalPart J hc g)
      (φ.val (c (DoubleCoset.mk V.finiteRationalPoints J g))) := by
  conv_lhs => rw [← V.finiteRationalEmbedding_classRationalPart_mul_rep_mul J hc g]
  rw [((V.mem_algebraicModularFormsOfLevel_iff ρ).mp hφ).2, MonoidHom.one_apply, one_smul]
  exact mem_coindV.mp φ.property _ _

end Class

/-! ### Edges of a split Hecke operator -/

section Edge

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {A W : Type*} [CommSemiring A]
  [AddCommMonoid W] [Module A W] {n : ℕ} {s : Fin n → ℤˣ} (V : FramedHermitianSpace E s)
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) {β : Type*}
  (t : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → β → GL (Fin n) (w.adicCompletion E))

/-- The **origin** of the edge `(x, b)`: the class of its point `c(x) · ι_w(t_x(b))`. -/
def splitEdgeOrigin (x : DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E (Fin n))) (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : β) :
    DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) :=
  DoubleCoset.mk V.finiteRationalPoints J (c x * ofSplitPlace E (Fin n) w hw (t x b))

/-- The **rational part** `γ_{x,b}` of the edge `(x, b)`, a rational point. -/
def splitEdgeRationalPart (x : DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E (Fin n))) (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : β) : unitaryGroupOf V.gram :=
  V.classRationalPart J hc (c x * ofSplitPlace E (Fin n) w hw (t x b))

/-- The **level part** `η_{x,b} ∈ J` of the edge `(x, b)`. -/
def splitEdgeLevelPart (x : DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E (Fin n))) (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : β) : J :=
  V.classLevelPart J hc (c x * ofSplitPlace E (Fin n) w hw (t x b))

/-- The point of an edge is `γ_{x,b} · c(origin(x, b)) · η_{x,b}`. -/
theorem rep_mul_ofSplitPlace_eq (x : DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E (Fin n))) (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : β) :
    c x * ofSplitPlace E (Fin n) w hw (t x b) =
      V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw t x b) *
        c (V.splitEdgeOrigin J c hw t x b) * V.splitEdgeLevelPart J c hc hw t x b :=
  (V.finiteRationalEmbedding_classRationalPart_mul_rep_mul J hc _).symm

/-- **The split Hecke operator at a class representative.** Let `J` contain `K_w`, and for each
class `x` let `t_x` be a coset system of `GL_n(𝒪_w) η_j GL_n(𝒪_w)`, `η_j = diag(π 1_j, 1_{n-j})`.
For a form `φ` of level `J`, `(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`. -/
theorem splitHeckeOperator_apply_rep_eq_finsum {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (ht : ∀ x, Subgroup.IsCosetSystem
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (minusculeDiag π n j) (t x))
    (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) (x : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ).val
        (c x) =
      ∑ᶠ b, V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hw t x b)
        (φ.val (c (V.splitEdgeOrigin J c hw t x b))) := by
  have hlevel := ((V.mem_algebraicModularFormsOfLevel_iff ρ).mp hφ).2
  have hsph : φ ∈ (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitSphericalVectors
      w hw := (mem_splitSphericalVectors_iff hw).mpr fun g hg ↦ Subtype.ext <| funext fun y ↦ by
    simpa using hlevel ⟨g, hJ hg⟩ y
  obtain ⟨e, -⟩ := (ht x).exists_equiv (Subgroup.isCosetSystem_out_mul _ _ _)
  have : Fintype β := @Fintype.ofFinite _ (Finite.of_equiv _ e.symm)
  rw [splitHeckeOperator_apply_eq_finsum_of_isCosetSystem hw hϖ hπ (ht x) hsph,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coe_coind_apply]
  exact V.apply_eq_coefficientRep_classRationalPart ρ J hc hφ _

/-- **The split Hecke operator at a class representative, over parahoric cosets.** For integral
representatives `g_b` of the cosets `b` of the two-block parahoric subgroup of `GL_n(𝒪_w)`, the
edges are `t(b) = g_b η_j`, and `(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`. -/
theorem splitHeckeOperator_apply_rep_eq_finsum_parahoric {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (g : GL (Fin n) (w.adicCompletionIntegers E) ⧸
      parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E)) →
        GL (Fin n) (w.adicCompletionIntegers E)) (hg : ∀ q, QuotientGroup.mk (g q) = q)
    (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) (x : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ).val
        (c x) =
      ∑ᶠ b, V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hw
          (fun _ b ↦ GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j) x b)
        (φ.val (c (V.splitEdgeOrigin J c hw
          (fun _ b ↦ GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j) x b))) :=
  V.splitHeckeOperator_apply_rep_eq_finsum ρ J c hc hw _ hϖ hπ
    (fun _ ↦ isCosetSystem_minusculeDiag_of_parahoric hϖ hπ hg) hJ hφ x

end Edge

end FramedHermitianSpace

end TauCeti
