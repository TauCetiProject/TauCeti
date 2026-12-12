/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Parahoric
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation

/-!
# Split Hecke operators on algebraic modular forms at class representatives

Let `V` be a hermitian space with an adelic frame, `Γ_{V,f}` its finite rational points, `J` a
subgroup of `G_f` and `c` a family of representatives of the classes `Γ_{V,f} \ G_f / J`. Every
point `g ∈ G_f` factors as `g = γ_f · c(y) · η`, with `γ` a rational point, `y` the class of `g`
and `η ∈ J`. For a form `φ` of level `J` this gives `φ(g) = ρ(γ_∞) φ(c(y))`, by left invariance
under the rational points and right invariance under `J`. By weak approximation the
representatives can be chosen integral at any finite set of places.

At a split place `w`, write `T_{w,j}` for the Hecke operator of
`GL_n(𝒪_w) η_j GL_n(𝒪_w)`, `η_j = diag(π 1_j, 1_{n-j})`. An **edge** `(x, b)` is a class `x` and
a member `b` of a coset system `t_x` of this double coset; its point is `c(x) · ι_w(t_x(b))`. The
**origin** of the edge is the class of that point, and its factorisation gives the **rational
part** `γ_{x,b}` and the **level part** `η_{x,b} ∈ J`. If `J` contains `K_w = ι_w(GL_n(𝒪_w))`, then
`(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`, with `γ_{x,b}` acting in the weight.

If the representatives are integral at `w`, the parahoric cosets `b` of `GL_n(𝒪_w)` with
integral representatives `β_b` give the coset systems `t_x(b) = c(x)_w⁻¹ β_b η_j`: the point of
`(x, b)` is `c(x)` with its component at `w` replaced by `β_b η_j` (and the component at `conj w`
accordingly). If moreover `J` is integral at `w`, then `(γ_{x,b})_w⁻¹ β_b η_j` is integral at
`w`, that is `γ_{x,b}⁻¹ = g η_j⁻¹ β_b⁻¹` at `w` with `g ∈ GL_n(𝒪_w)`.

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
* `TauCeti.FramedHermitianSpace.exists_rep_mem_integralOn`: representatives integral at a finite
  set of places.
* `TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum`: the Hecke operator at a
  representative is the sum over the edges into it, for any coset systems.
* `TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum_parahoric`: the same sum
  over the parahoric cosets, with the points obtained by replacing the component at `w`.
* `TauCeti.FramedHermitianSpace.proj_splitEdgeRationalPart_inv_mul_mem`: the rational part of an
  edge differs from the component at `w` of its point by a matrix integral at `w`.

## Attribution

The statements follow `New.Columns.HeckeEdges.heckeSplit_apply_rep`, the structure
`New.Columns.HeckeEdges` (with its field `rationalPart_inv`) and `New.Columns.nonempty_heckeEdges`
in `grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` of grh-lean (revision `72fead1`,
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

/-- **Representatives integral at finitely many places.** For a finite set `S` of finite places,
the classes `Γ_{V,f} \ G_f / J` have a family of representatives whose components at every place
of `S` lie in `GL_n(𝒪_v)`. -/
theorem exists_rep_mem_integralOn (S : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
        (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι,
      (∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q) ∧
        ∀ q, c q ∈ integralOn E ι (S : Set (HeightOneSpectrum (𝓞 E))) := by
  choose γ hγ using fun q : DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E ι)) (J : Set (finiteAdelicUnitaryGroup E ι)) ↦
      V.exists_finiteRationalEmbedding_mul_mem_integralOn S q.out
  refine ⟨fun q ↦ V.finiteRationalEmbedding (γ q) * q.out, fun q ↦ ?_, hγ⟩
  rw [← DoubleCoset.out_eq' q, DoubleCoset.eq]
  exact ⟨(V.finiteRationalEmbedding (γ q))⁻¹, inv_mem (V.finiteRationalPoints_def ▸ ⟨γ q, rfl⟩),
    1, one_mem _, by rw [DoubleCoset.out_eq', inv_mul_cancel_left, mul_one]⟩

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

/-- **The rational part at `w`.** If the representatives are integral at `w` and `J` is integral at
`w`, then `γ_{x,b}⁻¹ · c(x)_w · t_x(b)` is integral at `w`: the rational part of an edge is the
component at `w` of its point up to right multiplication by `GL_n(𝒪_w)`. For the coset systems
of `splitHeckeOperator_apply_rep_eq_finsum_parahoric`, `c(x)_w · t_x(b) = β_b η_j`. -/
theorem proj_splitEdgeRationalPart_inv_mul_mem
    (hcw : ∀ y, c y ∈ integralOn E (Fin n) {w}) (hJw : J ≤ integralOn E (Fin n) {w})
    (x : DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n))) (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : β) :
    (proj E (Fin n) w (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw t x b)))⁻¹ *
        (proj E (Fin n) w (c x) * t x b) ∈
      (GeneralLinearGroup.map (n := Fin n) (w.adicCompletionIntegers E).subtype).range := by
  rw [← proj_ofSplitPlace_self hw (t x b), ← map_mul, V.rep_mul_ofSplitPlace_eq J c hc hw t x b,
    map_mul, map_mul, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (mem_integralOn_iff.mp (hcw _) w rfl)
    (mem_integralOn_iff.mp (hJw (V.splitEdgeLevelPart J c hc hw t x b).property) w rfl)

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

/-- **The split Hecke operator at a class representative, over parahoric cosets.** Let the
representatives `c(x)` be integral at `w`, and let `β_b` be integral representatives of the cosets
`b` of the two-block parahoric subgroup of `GL_n(𝒪_w)`. The point of the edge `(x, b)`, for the
coset system `t_x(b) = c(x)_w⁻¹ β_b η_j`, is `c(x)` with its component at `w` replaced by `β_b η_j`
(`TauCeti.finiteAdelicUnitaryGroup.proj_mul_ofSplitPlace_inv_proj_mul`), and
`(T_{w,j} φ)(c(x)) = Σ_b γ_{x,b} · φ(c(origin(x, b)))`. -/
theorem splitHeckeOperator_apply_rep_eq_finsum_parahoric {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (g : GL (Fin n) (w.adicCompletionIntegers E) ⧸
      parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E)) →
        GL (Fin n) (w.adicCompletionIntegers E)) (hg : ∀ q, QuotientGroup.mk (g q) = q)
    (hcw : ∀ x, c x ∈ integralOn E (Fin n) {w}) (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ J 1) (x : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ).val
        (c x) =
      ∑ᶠ b, V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hw (fun y b ↦
          (proj E (Fin n) w (c y))⁻¹ *
            (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) x b)
        (φ.val (c (V.splitEdgeOrigin J c hw (fun y b ↦ (proj E (Fin n) w (c y))⁻¹ *
          (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) x b))) := by
  refine V.splitHeckeOperator_apply_rep_eq_finsum ρ J c hc hw _ hϖ hπ (fun y ↦ ?_) hJ hφ x
  -- Left translation by `c(y)_w⁻¹ ∈ GL_n(𝒪_w)` permutes the cosets of the double coset.
  have hd : (proj E (Fin n) w (c y))⁻¹ ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    inv_mem (mem_integralOn_iff.mp (hcw y) w rfl)
  refine (Subgroup.isCosetSystem_congr_of_mem ?_).mp <|
    Subgroup.IsCosetSystem.mul_left_of_mem_normalizer (Subgroup.le_normalizer hd)
      (isCosetSystem_minusculeDiag_of_parahoric hϖ hπ hg)
  exact DoubleCoset.mem_doubleCoset.mpr ⟨_, hd, 1, one_mem _, (mul_one _).symm⟩

end Edge

end FramedHermitianSpace

end TauCeti
