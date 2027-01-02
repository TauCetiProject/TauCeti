/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.UltrametricFourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.ResidueReduction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.U1ClassGroup
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Scalar
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Twisted class sums on the finite adelic points of `U(1)`

Let `E` be a CM field, `S` a finite set of finite places of `E` and `G_f = U(1)(𝔸_f)` the finite
adelic unitary group of rank one, which is commutative. Let `Γ ≤ G_f` contain the rational points
`U(1)(E)`, let `K ≤ G_f` contain the principal level `K(∏_{v ∈ S} v)`, and suppose that
`Γ \ G_f / K = G_f ⧸ (Γ ⊔ K)` is finite. For every function `s` on `G_f`, every ultrametric place
`ι` of `ℂ` and every choice of representatives `g` of the classes, there are a point `z` and a
weight-zero tame character `χ` of `[U(1)]` with tame part trivial off `S` such that
`|ι(s(1))| ≤ |ι(Σ_g χ(det(g z)) s(g z) / #(Γ \ G_f / K))|`.

The abstract pigeonhole is `Subgroup.exists_norm_le_norm_twistedClassSum`. The character it
produces is a character of the finite group `G_f ⧸ (Γ ⊔ K)`; the finite part `u ↦ u_f` of a
norm-one idele (`TauCeti.finiteAdelicUnitaryGroup.ofNormOne`) pulls it back to `[U(1)]`. The
pullback is trivial on the principal ideles, as `Γ` contains the rational points, and continuous,
as `K` contains the open principal level. On integral ideles it is trivial on the kernel of
reduction at `S`, so it is the product of residue characters at the places of `S`
(`MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy`).

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.exists_normOneTameCharacter_apply_detNormOneIdele`: a
  character of `U(1)(𝔸_f)` trivial on `H ⊇ U(1)(E) K(∏_{v ∈ S} v)` with `H` of finite index is
  `χ ∘ det` for a weight-zero tame character `χ` at `S`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_norm_le_norm_twistedClassSum`: the twisted class-sum
  bound.
* `TauCeti.GlobalNumberFields.NormOneTameCharacter.exists_apply_ideleDivConj_ofFiniteIdele`: a
  complex character of finite order of the norm-one class group `Cl_Q`
  (`TauCeti.GlobalNumberFields.U1ClassGroup Q`) is `y ↦ ξ(y / star y)` for a weight-zero tame
  character `ξ` of modulus `Q`.

## References

This follows `New.exists_norm_le_norm_twisted_classSum` and
`New.rationalU1_sup_integralU1_le_comap` in
`grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean`, and `New.AutChar.exists_mem_tameChars`
in `grh/src/Lib/ClassField/HeckeCharacter/Basic.lean`, of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
`NormOneTameCharacter.exists_apply_ideleDivConj_ofFiniteIdele` is the step of
`New.Selmer.exists_tameChar_invAvatar_eq` in `grh/src/New/Congruences/Selmer/ClassSums.lean`
there that reads a character of `U(1)(𝔸) ⧸ (rationalU1 ⊔ integralU1 I)` as a tame character.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing IsMulCommutative

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Characters of the classes of `U(1)(𝔸_f)` come from tame characters.** Let `H ≤ U(1)(𝔸_f)` be
of finite index, contain the rational points and the principal level `K(∏_{v ∈ S} v)`, and let `χ`
be a character trivial on `H`. Then `χ = ξ ∘ det` for a weight-zero tame character `ξ` of `[U(1)]`
whose tame part is trivial off `S`. -/
theorem exists_normOneTameCharacter_apply_detNormOneIdele
    {S : Finset (HeightOneSpectrum (𝓞 E))}
    {H : Subgroup (finiteAdelicUnitaryGroup E Unit)} [Finite (finiteAdelicUnitaryGroup E Unit ⧸ H)]
    (hΓ : ∀ (γ : Eˣ) (g : finiteAdelicUnitaryGroup E Unit),
      (g : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit (FiniteAdeleRing.unitEmbedding _ E γ) →
        g ∈ H)
    (hK : principalUnitaryLevel E Unit (∏ v ∈ S, v.asIdeal) ≤ H)
    (χ : finiteAdelicUnitaryGroup E Unit →* ℂˣ) (hχ : H ≤ χ.ker) :
    ∃ ξ : NormOneTameCharacter (maximalRealSubfield E) E S, ∀ g,
      (ξ.toContinuousMonoidHom (detNormOneIdele E g) : ℂ) = χ g := by
  classical
  -- The values of `χ` are roots of unity, of order dividing the index of `H`.
  have hnorm (g) : (χ g : ℂ) ∈ Submonoid.unitSphere ℂ := by
    have hg : g ^ Nat.card (_ ⧸ H) ∈ H := by
      simpa only [Subgroup.index_eq_card] using H.pow_index_mem g
    refine mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one ?_
      (Nat.card_pos (α := finiteAdelicUnitaryGroup E Unit ⧸ H)).ne')
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ hg, Units.val_one]
  -- The pullback `χ₀ = χ ∘ ofNormOne` as a `Circle`-valued character, and its evaluation rule.
  let χ₀ : normOneIdeles (maximalRealSubfield E) E →* Circle :=
    (((Units.coeHom ℂ).comp χ).codRestrict (Submonoid.unitSphere ℂ) hnorm).comp (ofNormOne E)
  have hχ₀_apply (x) : (χ₀ x : ℂ) = χ (ofNormOne E x) := rfl
  have hχ₀ (x) (hx : ofNormOne E x ∈ H) : χ₀ x = 1 :=
    Circle.ext (by rw [hχ₀_apply, MonoidHom.mem_ker.mp (hχ hx), Units.val_one, Circle.coe_one])
  -- `χ₀` is trivial on the preimage of the open principal level, so it is continuous.
  have hN : (∏ v ∈ S, v.asIdeal) ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun v _ ↦ v.ne_bot
  have hcont : Continuous χ₀ := by
    refine continuous_of_continuousAt_one χ₀ (tendsto_const_nhds.congr' ?_)
    filter_upwards [continuous_ofNormOne.continuousAt.preimage_mem_nhds
      ((isOpen_principalUnitaryLevel hN).mem_nhds (by simp))] with x hx
    exact (map_one χ₀).trans (hχ₀ x (hK hx)).symm
  -- On integral ideles, `χ₀` factors through the reduction at the places of `S`.
  obtain ⟨F, hF⟩ := (MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy
    (normOneResidueReduction (maximalRealSubfield E) E S)
    (χ₀.comp (normOneIntegralIdeles _ E).subtype)).2 fun x hx ↦
      hχ₀ x (hK (ofNormOne_mem_principalUnitaryLevel x hx))
  -- `Γ` contains the rational points, so `χ₀` is trivial on the principal ideles.
  have hprin (x : normOneIdeles (maximalRealSubfield E) E)
      (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : χ₀ x = 1 := by
    obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.mp hx
    exact hχ₀ x (hΓ γ _ (by rw [coe_ofNormOne, ← hγ, IdeleGroup.toFiniteIdele_unitEmbedding]))
  refine ⟨⟨⟨χ₀, hcont⟩, hprin, fun w ↦ F.comp (MonoidHom.mulSingle
      (fun w : S ↦ (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ) w),
    fun x hx ↦ ?_⟩, fun g ↦ ?_⟩
  · have hx' := mem_normOneIntegralIdeles.2 hx
    have h := DFunLike.congr_fun hF ⟨x, hx'⟩
    rw [MonoidHom.comp_apply, ← Finset.univ_prod_mulSingle
      (normOneResidueReduction (maximalRealSubfield E) E S ⟨x, hx'⟩), map_prod] at h
    simpa using h.symm
  · -- `ξ` evaluates as `χ₀`, being built from it above.
    exact (hχ₀_apply (detNormOneIdele E g)).trans (by rw [ofNormOne_detNormOneIdele])

/-- **The twisted class-sum bound for `U(1)`.**
Let `Γ ≤ U(1)(𝔸_f)` contain the rational points, let `K` contain the principal level
`K(∏_{v ∈ S} v)`, and let `rep` choose representatives of the finitely many classes
`Γ \ U(1)(𝔸_f) / K = U(1)(𝔸_f) ⧸ (Γ ⊔ K)`. For every function `s` and every ring homomorphism
`ι` from `ℂ` to an ultrametric field, there are a point `z` and a weight-zero tame character `ξ` at
`S` such that the class sum of `g ↦ ξ(det(g z)) s(g z)`, divided by the number of classes, has
norm under `ι` at least `‖ι (s 1)‖`. -/
theorem exists_norm_le_norm_twistedClassSum {F : Type*} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) (S : Finset (HeightOneSpectrum (𝓞 E)))
    {Γ K : Subgroup (finiteAdelicUnitaryGroup E Unit)}
    (hΓ : ∀ (γ : Eˣ) (g : finiteAdelicUnitaryGroup E Unit),
      (g : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit (FiniteAdeleRing.unitEmbedding _ E γ) →
        g ∈ Γ)
    (hK : principalUnitaryLevel E Unit (∏ v ∈ S, v.asIdeal) ≤ K)
    [Fintype (finiteAdelicUnitaryGroup E Unit ⧸ Γ ⊔ K)]
    (rep : finiteAdelicUnitaryGroup E Unit ⧸ Γ ⊔ K → finiteAdelicUnitaryGroup E Unit)
    (hrep : ∀ q, QuotientGroup.mk (rep q) = q) (s : finiteAdelicUnitaryGroup E Unit → ℂ) :
    ∃ (z : finiteAdelicUnitaryGroup E Unit) (ξ : NormOneTameCharacter (maximalRealSubfield E) E S),
      ‖ι (s 1)‖ ≤ ‖ι ((Fintype.card (finiteAdelicUnitaryGroup E Unit ⧸ Γ ⊔ K) : ℂ)⁻¹ *
        ∑ q, (ξ.toContinuousMonoidHom (detNormOneIdele E (rep q * z)) : ℂ) * s (rep q * z))‖ := by
  obtain ⟨z, χ, hχ, hle⟩ := (Γ ⊔ K).exists_norm_le_norm_twistedClassSum ι rep hrep s 1
  obtain ⟨ξ, hξ⟩ := exists_normOneTameCharacter_apply_detNormOneIdele
    (fun γ g hg ↦ Subgroup.mem_sup_left (hΓ γ g hg)) (hK.trans le_sup_right) χ hχ
  exact ⟨z, ξ, by simpa only [hξ] using hle⟩

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.GlobalNumberFields.NormOneTameCharacter

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

open finiteAdelicUnitaryGroup in
/-- **Characters of `Cl_Q` come from tame characters.** A complex character `χ` of the norm-one
class group `Cl_Q` with finitely many values is `y ↦ ξ(y / star y)` on the finite ideles, for a
weight-zero tame character `ξ` of modulus `Q`. The finiteness hypothesis is only needed because
`Cl_Q` is not yet known to be finite here (there is no `Finite (U1ClassGroup Q)` instance). -/
theorem exists_apply_ideleDivConj_ofFiniteIdele {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (χ : U1ClassGroup (Q : Set (HeightOneSpectrum (𝓞 E))) →* ℂˣ) (hχ : (Set.range χ).Finite) :
    ∃ ξ : NormOneTameCharacter (maximalRealSubfield E) E Q, ∀ y : (𝔸ᶠ[E])ˣ,
      (ξ.toContinuousMonoidHom (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)) : ℂ) =
        χ (divConjClass Q y) := by
  -- The determinant `g ↦ det g` from `U(1)(𝔸_f)` to the norm-one finite ideles.
  let φ : finiteAdelicUnitaryGroup E Unit →* unitarySubgroup (𝔸ᶠ[E])ˣ :=
    ((IdeleGroup.toFiniteIdele (𝓞 E) E).comp
      ((normOneIdeles _ E).subtype.comp (detNormOneIdele E))).codRestrict _ fun g ↦
        mem_unitary_units_iff.2
          (toFiniteIdele_mem_unitary_of_mem_normOneIdeles (detNormOneIdele E g).property)
  have hφ (g) : (φ g : (𝔸ᶠ[E])ˣ) = Matrix.GeneralLinearGroup.det (g : GL Unit 𝔸ᶠ[E]) := by
    change IdeleGroup.toFiniteIdele (𝓞 E) E (detNormOneIdele E g : IdeleGroup (𝓞 E) E) = _
    rw [coe_detNormOneIdele, coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
  let χ' := χ.comp ((QuotientGroup.mk' _).comp φ)
  have : Finite (finiteAdelicUnitaryGroup E Unit ⧸ χ'.ker) :=
    (QuotientGroup.quotientKerEquivRange χ').finite_iff.2 <| Set.Finite.to_subtype <|
      hχ.subset fun _ ⟨g, hg⟩ ↦ ⟨_, hg⟩
  have hker (g) (hg : φ g ∈ u1ClassSubgroup Q) : g ∈ χ'.ker := by
    simp [χ', (QuotientGroup.eq_one_iff _).2 hg]
  -- `χ'` kills the rational points and the principal level of `Q`.
  have hΓ (γ : Eˣ) (g : finiteAdelicUnitaryGroup E Unit)
      (hg : (g : GL Unit 𝔸ᶠ[E]) = Matrix.GeneralLinearGroup.scalar Unit
        (FiniteAdeleRing.unitEmbedding _ E γ)) : g ∈ χ'.ker :=
    hker g (mem_u1ClassSubgroup_of_mem_range ⟨γ, by simp [hφ, hg]⟩)
  have hK : principalUnitaryLevel E Unit (∏ v ∈ Q, v.asIdeal) ≤ χ'.ker := fun g hg ↦ by
    obtain ⟨hint, hval⟩ := mem_principalUnitaryLevel_iff_forall_valued_le.1 hg
    refine hker g (mem_u1ClassSubgroup_of_mem_integralUnits ?_ fun w hw ↦ ?_)
    · rw [hφ]
      exact integralAdelicUnitaryGroup.det_mem_integralUnits ⟨g, hint⟩
    · have h := hval w 1 one_pos (by
        rw [pow_one]
        exact Ideal.prod_le_inf.trans (Finset.inf_le (f := HeightOneSpectrum.asIdeal) hw)) () ()
      rw [ValuationSubring.mem_principalUnitGroup_iff,
        ← (Valued.v.isEquiv_valuation_valuationSubring).lt_one_iff_lt_one,
        FiniteAdeleRing.coe_unitsProj_apply, hφ, ← val_det_proj,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique]
      exact h.trans_lt (by simp)
  obtain ⟨ξ, hξ⟩ := exists_normOneTameCharacter_apply_detNormOneIdele hΓ hK χ' le_rfl
  refine ⟨ξ, fun y ↦ ?_⟩
  set x := ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)
  have hx : detNormOneIdele E (ofNormOne E x) = x := Subtype.ext <| by
    rw [coe_detNormOneIdele, coe_detNormOne, coe_ofNormOne, coe_ideleDivConj_ofFiniteIdele]
    simp
  have hy : φ (ofNormOne E x) = finiteIdeleDivConj E y := Subtype.ext <| by
    rw [hφ, coe_ofNormOne, coe_ideleDivConj_ofFiniteIdele]
    simp
  rw [← hx, hξ]
  simp [χ', hy]

end TauCeti.GlobalNumberFields.NormOneTameCharacter
