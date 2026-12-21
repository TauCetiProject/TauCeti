/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent.Kronecker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction

/-!
# The Weil representation on local data at the finite places

Let `E` be a CM field with Weil data, `A` a set of finite places disjoint from its conjugate, and
`π : 𝔸_f → F` a ring homomorphism reading `A` (`TauCeti.ReadsAt`), for instance the projection to
the product of the completions at a finite set `A`. For a Fock vector `v` and a locally constant
function `Ψ` with compact support on `Fⁿ`, let `v ⊗ (Ψ ∘ π)·vac` be the local datum
(`TauCeti.WeilData.localDatum`).

A finite point `g` integral at every place outside `A ∪ conj A` sends the local datum of `Ψ` to a
multiple of the local datum of `x ↦ Ψ(π(g)⁻¹ x)`. The multiple is `conj χ_𝔸(det g_A)`, where
`χ_𝔸` is the adelic character of the Weil data and `g_A` is the matrix equal to `g` at the places
of `A` and to `1` elsewhere. This covers the points supported on `A ∪ conj A` and the integral
points, for which the multiple is `1`.

For the Weil representation `ω_{a,b}` of a pair of unitary groups, a pair `(k, k′)` of such points
sends the local datum of a function `Ψ` of `n′ × n` matrices over `F` to a multiple of the local
datum of `x ↦ Ψ(π(k′)⁻¹ x π(k))`. Here `x ↦ π(k′) x π(k)⁻¹` is the Kronecker matrix
`π(k′) ⊗ (π(k)⁻¹)ᵀ`.

## Main results

* `TauCeti.WeilData.dataWeilRep_ofFinite_localDatum`: finite points integral outside `A ∪ conj A`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_localDatum_of_mem_integralAdelicUnitaryGroup`: integral
  finite points.
* `TauCeti.WeilData.pairWeilRep_ofFinite_localDatum`: pairs of finite points integral outside
  `A ∪ conj A`.
* `TauCeti.WeilData.pairWeilRep_ofFinite_localDatum_of_mem_integralAdelicUnitaryGroup`: integral
  pairs.

## Attribution

Adapted from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean):
`New.Exchange.ReadsAt.pairWeil_localDatum_of_mem_stdLevel` in
`src/Lib/Weil/DualPair/ThetaIntegrals.lean` and
`New.Exchange.ReadsAt.pairWeil_localDatum_of_mem_supportedOn` in
`src/New/Determinant/Exchange/EquivariantDifference.lean`. There the points are either integral or
supported on `A ∪ conj A`; here one statement covers the points integral outside `A ∪ conj A`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace WeilData

/-- For `g ∈ K₀`, the determinant of the cut of `g` along the indicator `e_S` of a set `S` of finite
places is an everywhere-integral finite idele. -/
private theorem det_cutGL_indicatorOne_mem_integralUnits {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : Type*} [Fintype n] [DecidableEq n] {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) (S : Set (HeightOneSpectrum (𝓞 E))) :
    GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E])) ∈
      integralUnits (𝓞 E) E := by
  obtain ⟨u, hu⟩ := (isIdempotentElem_indicatorOne S).cutGL_mem_range_integralGL
    (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hg)
  rw [← hu, integralGL_def]
  exact det_map_mem_integralUnits u

section Single

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} [DecidableEq (InfinitePlace E)]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)

omit [IsTopologicalRing F] in
/-- **Integral finite points with `π(g) = 1` fix the local data**: if `g ∈ K₀` has `π(g) = 1`, then
`ω(g)(v ⊗ (Ψ ∘ π)·vac) = v ⊗ (Ψ ∘ π)·vac`. -/
theorem dataWeilRep_ofFinite_localDatum_eq_self_of_mem_integralAdelicUnitaryGroup
    {g : finiteAdelicUnitaryGroup E n} (hg : g ∈ integralAdelicUnitaryGroup E n)
    (hπ : GeneralLinearGroup.map π (g : GL n 𝔸ᶠ[E]) = 1)
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.localDatum s hc h Ψ v) =
      W.localDatum s hc h Ψ v := by
  have hact (x : n → 𝔸ᶠ[E]) : π ∘ (g • x) = π ∘ x := by
    rw [Subgroup.smul_def, comp_smul_eq_map_smul, hπ, one_smul]
  have hact' (x : n → 𝔸ᶠ[E]) : π ∘ (g⁻¹ • x) = π ∘ x := by
    rw [← hact (g⁻¹ • x), smul_inv_smul]
  have hbox : (fun x : n → 𝔸ᶠ[E] ↦ (integralBox (K := E) (ι := n) A : Set (n → 𝔸ᶠ[E])).indicator
      (fun _ ↦ (1 : ℂ)) (g • x)) = (integralBox (K := E) (ι := n) A : Set _).indicator
        fun _ ↦ 1 := by
    classical
    funext x
    have hx (i : n) : π ((g • x) i) = π (x i) := congrFun (hact x) i
    simp only [Set.indicator_apply, SetLike.mem_coe, h.mem_integralBox_iff_forall_map_mem, hx]
  have hΨ : IsSchwartzBruhatAbove A fun x : n → 𝔸ᶠ[E] ↦ Ψ.val (π ∘ x) :=
    h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  rw [localDatum_def, dataWeilRep_ofFinite_realIntegrated,
    W.dataWeilRep_schrodingerOp h₄ h₇ hc hΨ]
  simp only [adelicUnitaryGroup.finitePart_ofFinite, hact', hbox]
  rw [schrodingerOp_indicator, projOn_dataVacuum,
    W.dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup h₄ h₇ hg]

/-- The case of `dataWeilRep_ofFinite_localDatum` for points supported on `A ∪ conj A`. -/
private theorem dataWeilRep_ofFinite_localDatum_of_mem_supportedOn
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (A ∪ conjPlace ⁻¹' A))
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.localDatum s hc h Ψ v) =
      conj (W.adelicChar.finitePart
          (det ((isIdempotentElem_indicatorOne A).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) •
        W.localDatum s hc h (compactlySupportedRep ℂ (GL n F) (n → F) ℂ
          (GeneralLinearGroup.map π (g : GL n 𝔸ᶠ[E])) Ψ) v := by
  have hΨ : IsSchwartzBruhatAbove A fun x : n → 𝔸ᶠ[E] ↦ Ψ.val (π ∘ x) :=
    h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  rw [localDatum_def, dataWeilRep_ofFinite_realIntegrated,
    W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hΨ hg, map_smul, localDatum_def]
  simp only [compactlySupportedRep_apply_coe, Subgroup.smul_def, Subgroup.coe_inv,
    comp_smul_eq_map_smul, map_inv]

/-- **The Weil action of finite points on local data.** Let `π` read `A`, with `A` disjoint from its
conjugate, and let `g ∈ G_f` be integral at every place outside `A ∪ conj A`. Then
`ω(g)(v ⊗ (Ψ ∘ π)·vac) = conj χ_𝔸(det g_A) · v ⊗ (Ψ′ ∘ π)·vac`, where `Ψ′(x) = Ψ(π(g)⁻¹ x)`, `χ_𝔸`
is the adelic character of the Weil data and `g_A` is the matrix equal to `g` at the places of `A`
and to `1` elsewhere. -/
theorem dataWeilRep_ofFinite_localDatum {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n (A ∪ conjPlace ⁻¹' A)ᶜ)
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.localDatum s hc h Ψ v) =
      conj (W.adelicChar.finitePart
          (det ((isIdempotentElem_indicatorOne A).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) •
        W.localDatum s hc h (compactlySupportedRep ℂ (GL n F) (n → F) ℂ
          (GeneralLinearGroup.map π (g : GL n 𝔸ᶠ[E])) Ψ) v := by
  set T := A ∪ conjPlace ⁻¹' A
  have hT : conjPlace ⁻¹' T = T := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  have hTc : conjPlace ⁻¹' Tᶜ = Tᶜ := by rw [Set.preimage_compl, hT]
  -- `g = a b`, with `a` supported on `T` and `b ∈ K₀` equal to `1` on `T`.
  set a := finiteAdelicUnitaryGroup.cut E n T hT g with ha
  set b := finiteAdelicUnitaryGroup.cut E n Tᶜ hTc g
  have hcutA : (isIdempotentElem_indicatorOne A).cutGL (a : GL n 𝔸ᶠ[E]) =
      (isIdempotentElem_indicatorOne A).cutGL (g : GL n 𝔸ᶠ[E]) := by
    have hAT : A ∩ T = A := Set.inter_eq_left.2 Set.subset_union_left
    ext : 1
    simp only [ha, finiteAdelicUnitaryGroup.coe_cut, IsIdempotentElem.cutGL_cutGL,
      IsIdempotentElem.val_cutGL, indicatorOne_mul_indicatorOne, hAT]
  have hcutB : (isIdempotentElem_indicatorOne A).cutGL (b : GL n 𝔸ᶠ[E]) = 1 :=
    finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_one_of_mem_supportedOn
      (Set.disjoint_compl_right_iff_subset.2 Set.subset_union_left)
      (finiteAdelicUnitaryGroup.cut_mem_supportedOn hTc g)
  have hπa : GeneralLinearGroup.map π (a : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.map π (g : GL n _) := by
    rw [← h.map_cutGL, hcutA, h.map_cutGL]
  have hπb : GeneralLinearGroup.map π (b : GL n 𝔸ᶠ[E]) = 1 := by
    rw [← h.map_cutGL, hcutB, map_one]
  have hbK : b ∈ integralAdelicUnitaryGroup E n :=
    (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hTc).2 hg
  conv_lhs => rw [← finiteAdelicUnitaryGroup.cut_mul_cut_compl hT g]
  rw [map_mul, map_mul, mul_apply_eq_comp,
    W.dataWeilRep_ofFinite_localDatum_eq_self_of_mem_integralAdelicUnitaryGroup h₄ h₇ hc h hbK
      hπb,
    W.dataWeilRep_ofFinite_localDatum_of_mem_supportedOn h₄ h₇ hc h
      (finiteAdelicUnitaryGroup.cut_mem_supportedOn hT g), hcutA, hπa]

/-- **Integral finite points act on local data through `π`**: for `g ∈ K₀`,
`ω(g)(v ⊗ (Ψ ∘ π)·vac) = v ⊗ (Ψ′ ∘ π)·vac` with `Ψ′(x) = Ψ(π(g)⁻¹ x)`. -/
theorem dataWeilRep_ofFinite_localDatum_of_mem_integralAdelicUnitaryGroup
    {g : finiteAdelicUnitaryGroup E n} (hg : g ∈ integralAdelicUnitaryGroup E n)
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.localDatum s hc h Ψ v) =
      W.localDatum s hc h (compactlySupportedRep ℂ (GL n F) (n → F) ℂ
        (GeneralLinearGroup.map π (g : GL n 𝔸ᶠ[E])) Ψ) v := by
  rw [W.dataWeilRep_ofFinite_localDatum h₄ h₇ hc h
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _ hg),
    W.finitePart_adelicChar_eq_one_of_mem_integralUnits
      (det_cutGL_indicatorOne_mem_integralUnits hg A),
    Units.val_one, map_one, one_smul]

end Single

section Pair

open adelicUnitaryGroup TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  [DecidableEq (InfinitePlace E)]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)

/-- **The Weil representation of a pair on local data at the finite places.** Let `π` read `A`, with
`A` disjoint from its conjugate, and let `k ∈ G_f(n)`, `k′ ∈ G_f(n′)` be integral at every place
outside `A ∪ conj A`. Then `ω_{a,b}((1, k), (1, k′))(v ⊗ (Ψ ∘ π)·vac)` is
`a(det k′) b(det k)⁻¹ · conj χ_𝔸(det(k′_A)^{|n|} det(k_A)^{-|n′|})` times `v ⊗ (Ψ′ ∘ π)·vac`, where
`Ψ′(x) = Ψ(π(k′)⁻¹ x π(k))` on `n′ × n` matrices, `χ_𝔸` is the adelic character of the Weil data
and `k_A` is the matrix equal to `k` at the places of `A` and to `1` elsewhere. -/
theorem pairWeilRep_ofFinite_localDatum {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n (A ∪ conjPlace ⁻¹' A)ᶜ)
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.integralOn E n' (A ∪ conjPlace ⁻¹' A)ᶜ)
    (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.localDatum (pairSigns s' s) hc h Ψ v) =
      ((pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) *
        conj (W.adelicChar.finitePart
          (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne A).cutGL (k' : GL n' 𝔸ᶠ[E])) ^
              Fintype.card n *
            (GeneralLinearGroup.det ((isIdempotentElem_indicatorOne A).cutGL (k : GL n 𝔸ᶠ[E])) ^
              Fintype.card n')⁻¹) : ℂ)) •
        W.localDatum (pairSigns s' s) hc h
          (compactlySupportedRep ℂ (GL (n' × n) F) (n' × n → F) ℂ
            (kroneckerHom (GeneralLinearGroup.map π (k' : GL n' 𝔸ᶠ[E]),
              inverseTranspose (GeneralLinearGroup.map π (k : GL n 𝔸ᶠ[E])))) Ψ) v := by
  rw [pairWeilRep_apply, ← ofFinite_finitePart_onHom_ofFinite,
    W.dataWeilRep_ofFinite_localDatum h₄ h₇ hc h
      (finitePart_onHom_ofFinite_mem_integralOn hk hk'),
    coe_finitePart_onHom_ofFinite_eq_kroneckerHom, IsIdempotentElem.cutGL_kroneckerHom,
    IsIdempotentElem.cutGL_inverseTranspose, det_kroneckerHom, map_kroneckerHom,
    map_inverseTranspose, det_inverseTranspose, inv_pow, smul_smul]

/-- **Integral pairs act on local data through `π`**: for `k ∈ K₀(n)` and `k′ ∈ K₀(n′)`,
`ω_{a,b}((1, k), (1, k′))(v ⊗ (Ψ ∘ π)·vac)` is `a(det k′) b(det k)⁻¹` times `v ⊗ (Ψ′ ∘ π)·vac`,
where `Ψ′(x) = Ψ(π(k′)⁻¹ x π(k))` on `n′ × n` matrices. -/
theorem pairWeilRep_ofFinite_localDatum_of_mem_integralAdelicUnitaryGroup
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ integralAdelicUnitaryGroup E n)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n')
    (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.localDatum (pairSigns s' s) hc h Ψ v) =
      (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') : ℂ) •
        W.localDatum (pairSigns s' s) hc h
          (compactlySupportedRep ℂ (GL (n' × n) F) (n' × n → F) ℂ
            (kroneckerHom (GeneralLinearGroup.map π (k' : GL n' 𝔸ᶠ[E]),
              inverseTranspose (GeneralLinearGroup.map π (k : GL n 𝔸ᶠ[E])))) Ψ) v := by
  rw [W.pairWeilRep_ofFinite_localDatum a b h₄ h₇ hc h
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _ hk)
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _ hk'),
    W.finitePart_adelicChar_eq_one_of_mem_integralUnits (mul_mem
      (pow_mem (det_cutGL_indicatorOne_mem_integralUnits hk' A) _)
      (inv_mem (pow_mem
        (det_cutGL_indicatorOne_mem_integralUnits hk A) _))),
    Units.val_one, map_one, mul_one]

end Pair

end WeilData

end TauCeti
