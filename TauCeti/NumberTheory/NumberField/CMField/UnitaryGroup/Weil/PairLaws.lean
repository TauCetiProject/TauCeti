/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel

/-!
# Real points and levels of the Weil representation of a pair

Let `E` be a CM field with a CM type `Φ` and Weil data, containing a primitive fourth and a
primitive seventh root of unity, `s`, `s′` sign vectors on `n`, `n′`, and `a`, `b` automorphic
characters of `U(1)`. The Weil representation of the pair is
`ω_{a,b}(g, h) = a(det h) · b(det g)⁻¹ · ω(x ↦ h x g⁻¹)` (`TauCeti.WeilData.pairWeilRep`). For a
Fock vector `v` of the real coordinates and a datum `f`, write `v ⊗ f` for the real insertion
(`TauCeti.WeilData.realIntegrated`).

If `a` has weight `γ` and `b` has weight `γ′`, that is, on norm-one ideles with trivial finite
part `a` and `b` are the weight characters of `γ` and `γ′`, then the real points act on `v` by
the real Weil action `ω_∞` of the pair with these weights (`TauCeti.realPairWeil`), and the finite
points act on `f`:

`ω_{a,b}((x, k), (y, k′))(v ⊗ f) = (ω_∞(x, y) v) ⊗ ω_{a,b}(k, k′) f`.

A datum of the finite part (the span of the finite Heisenberg translates of the vacuum) is fixed
by `ω_{a,b}(k, k′)` for `k`, `k′` in open subgroups of the finite unitary groups.

## Main results

* `TauCeti.fockBlockUnitary_infinitePart_onHom`: the Fock element of the real part of
  `x ↦ h x g⁻¹` is the block diagonal element of the actions `x ↦ h_w x g_w⁻¹` at the places.
* `TauCeti.CMType.coe_normOneWeightCharacter_det_ofInfinite`: the weight character of `γ` at the
  determinant of a real point `y` is `∏_w det(Φ_w y_w)^{γ_w}`.
* `TauCeti.WeilData.pairWeilRep_ofFinite_realIntegrated`,
  `TauCeti.WeilData.pairWeilRep_ofInfinite_realIntegrated`: finite points act on `f`, and real
  points act on `v` by `ω_∞`.
* `TauCeti.WeilData.pairWeilRep_realIntegrated`: the tensor law above.
* `TauCeti.WeilData.exists_openSubgroup_pairWeilRep_ofFinite_eq_self`: levels of finite data.

## Attribution

Ported from `New.pairWeil_integrated`, `New.pairWeil_integrated_fin`,
`New.pairWeil_integrated_all` and `New.exists_level_pairWeil` in
`src/Lib/Weil/DualPair/WeilAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the weights are a class `HasWeight` of
the characters, with a tame part; here they are a hypothesis on the ideles with trivial finite
part, which is all that the real points see.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix Filter Topology
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

namespace adelicUnitaryGroup

/-- `x ↦ h x g⁻¹` for finite points `g = (1, k)`, `h = (1, k′)` has archimedean part `1`. -/
@[simp]
theorem infinitePart_onHom_ofFinite (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    infinitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) = 1 :=
  Subtype.ext <| Units.ext <| by simp

/-- `x ↦ h x g⁻¹` for real points `g = (x, 1)`, `h = (y, 1)` has finite part `1`. -/
@[simp]
theorem finitePart_onHom_ofInfinite (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s') :
    finitePart E (pairSigns s' s) (onHom E s s' (ofInfinite E s x, ofInfinite E s' y)) = 1 :=
  Subtype.ext <| Units.ext <| by simp

/-- The determinant of a real point `(x, 1)` of `G(s)` has trivial finite part. -/
theorem toFiniteIdele_det_ofInfinite (x : infiniteAdelicUnitaryGroup E s) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (det E s (ofInfinite E s x) : IdeleGroup (𝓞 E) E) = 1 := by
  rw [toFiniteIdele_det, coe_ofInfinite, map_one]

end adelicUnitaryGroup

open adelicUnitaryGroup

/-- At an infinite place `w`, the action `x ↦ h x g⁻¹` of a pair read through `Φ_w` is the action
`TauCeti.Fock.pairHom` of the components `(Φ_w h_w, Φ_w g_w)`. -/
theorem fockUnitaryAt_infinitePart_onHom (Φ : CMType E) (w : InfinitePlace E)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    fockUnitaryAt Φ w (pairSigns s' s) (infinitePart E _ (onHom E s s' p)) =
      Fock.pairHom s' s (fockUnitaryAt Φ w s' (infinitePart E s' p.2),
        fockUnitaryAt Φ w s (infinitePart E s p.1)) := by
  -- Compare the matrices entrywise; `(Φ_w g_w)⁻¹` is `Φ_w` of `g_w⁻¹`.
  refine Subtype.ext <| Units.ext ?_
  rw [Fock.pairHom_val, ← Subgroup.coe_inv, ← map_inv, ← map_inv]
  simp only [coe_fockUnitaryAt, CMType.coe_unitaryAt, coe_infinitePart, coe_onHom_fst,
    Subgroup.coe_inv, Prod.fst_inv]
  -- Entrywise, `Φ_w` is a ring homomorphism, so it maps `h_{ik} (g⁻¹)_{lj}` to the product of the
  -- images.
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [kroneckerMap_apply]

variable [DecidableEq (InfinitePlace E)] in
/-- The Fock element of the real part of `x ↦ h x g⁻¹` is the block diagonal element of the
actions `x ↦ h_w x g_w⁻¹` of the components read through `Φ_w`
(`TauCeti.Fock.piPairHom`). -/
theorem fockBlockUnitary_infinitePart_onHom (Φ : CMType E)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    fockBlockUnitary Φ (pairSigns s' s) (infinitePart E _ (onHom E s s' p)) =
      Fock.piPairHom s' s (InfinitePlace E) (fun w ↦ fockUnitaryAt Φ w s' (infinitePart E s' p.2),
        fun w ↦ fockUnitaryAt Φ w s (infinitePart E s p.1)) := by
  rw [fockBlockUnitary_apply, Fock.piPairHom_apply]
  exact congrArg _ (funext fun w ↦ fockUnitaryAt_infinitePart_onHom Φ w p)

/-- The weight character of `γ` at the determinant of a real point `y = (y, 1)` of `G(s)` is
`∏_w det(Φ_w y_w)^{γ_w}`. -/
theorem CMType.coe_normOneWeightCharacter_det_ofInfinite (Φ : CMType E)
    (γ : InfinitePlace E → ℤ) (y : infiniteAdelicUnitaryGroup E s) :
    (Φ.normOneWeightCharacter γ (det E s (ofInfinite E s y)) : ℂ) =
      ∏ w : InfinitePlace E, (((fockUnitaryAt Φ w s y : GL n ℂ) : Matrix n n ℂ).det) ^ γ w := by
  rw [Φ.coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ γ w) ?_
  rw [coe_fockUnitaryAt, CMType.coe_unitaryAt, InfinitePlace.coe_ideleInfiniteCoord,
    coe_det_ofInfinite, IdeleGroup.coe_ofInfiniteIdele, ← CMType.infiniteAdeleToComplex_apply,
    GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

section Tensor

variable [DecidableEq (InfinitePlace E)]

/-- **Finite points act through the datum**: for finite points `k`, `k′`,
`ω_{a,b}((1, k), (1, k′))(v ⊗ f) = v ⊗ ω_{a,b}((1, k), (1, k′)) f`. -/
theorem pairWeilRep_ofFinite_realIntegrated (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (W.realIntegrated (pairSigns s' s) v f) =
      W.realIntegrated (pairSigns s' s) v
        (W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k') f) := by
  -- `x ↦ h x g⁻¹` is the finite point `(1, finitePart)`, which acts through `f`.
  have h := ofFinite_finitePart_mul_ofInfinite_infinitePart
    (onHom E s s' (ofFinite E s k, ofFinite E s' k'))
  rw [infinitePart_onHom_ofFinite, map_one, mul_one] at h
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smul, ← h, dataWeilRep_ofFinite_realIntegrated]

variable {γ γ' : InfinitePlace E → ℤ}

/-- **Real points act through the Fock vector**: suppose `a` has weight `γ` and `b` has weight
`γ′`, in the sense that `a(u) = ∏_w Φ_w(u_w)^{γ_w}` and `b(u) = ∏_w Φ_w(u_w)^{γ′_w}` (the weight
characters `Φ.normOneWeightCharacter γ`, `Φ.normOneWeightCharacter γ′`) for every norm-one idele `u`
with trivial finite part. Then for real points `x`, `y`,
`ω_{a,b}((x, 1), (y, 1))(v ⊗ f) = (ω_∞(x, y) v) ⊗ f`, with `ω_∞` the real Weil action of the
pair with weights `γ`, `γ′`. -/
theorem pairWeilRep_ofInfinite_realIntegrated
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (ofInfinite E s x, ofInfinite E s' y)
        (W.realIntegrated (pairSigns s' s) v f) =
      W.realIntegrated (pairSigns s' s) (realPairWeil Φ s s' γ γ' (x, y) v) f := by
  -- The determinants of real points have trivial finite part, so there `a`, `b` are the weight
  -- characters of `γ`, `γ′`.
  rw [pairWeilRep_apply, dataWeilRep_realIntegrated, finitePart_onHom_ofInfinite, map_one,
    map_one, one_apply_eq_self, fockBlockUnitary_infinitePart_onHom, realPairWeil_apply,
    Fock.piPairWeil_def, ← map_smul, _root_.smul_apply, pairCharacter_apply,
    Units.val_mul, Units.val_inv_eq_inv_val, ha _ (toFiniteIdele_det_ofInfinite y),
    hb _ (toFiniteIdele_det_ofInfinite x),
    CMType.coe_normOneWeightCharacter_det_ofInfinite,
    CMType.coe_normOneWeightCharacter_det_ofInfinite, Fock.piPairCharacter_apply, Units.coe_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  -- Both scalars are `∏_w det(Φ_w y_w)^{γ_w} · (det(Φ_w x_w)^{γ′_w})⁻¹`: unfold the character of
  -- `TauCeti.Fock.pairCharacter` and use `z ^ (-γ′) = (z ^ γ′)⁻¹`.
  simp [Fock.pairCharacter_apply, _root_.zpow_neg]

/-- **The tensor law of the Weil representation of a pair**: suppose `a` has weight `γ` and `b` has
weight `γ′`, in the sense that `a(u) = ∏_w Φ_w(u_w)^{γ_w}` and `b(u) = ∏_w Φ_w(u_w)^{γ′_w}` for
every norm-one idele `u` with trivial finite part. Then for `g = (x, k)` and
`h = (y, k′)`, `ω_{a,b}(g, h)(v ⊗ f) = (ω_∞(x, y) v) ⊗ ω_{a,b}((1, k), (1, k′)) f`, with `ω_∞` the
real Weil action of the pair with weights `γ`, `γ′`. -/
theorem pairWeilRep_realIntegrated
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ p (W.realIntegrated (pairSigns s' s) v f) =
      W.realIntegrated (pairSigns s' s)
        (realPairWeil Φ s s' γ γ' (infinitePart E s p.1, infinitePart E s' p.2) v)
        (W.pairWeilRep s s' a b h₄ h₇
          (ofFinite E s (adelicUnitaryGroup.finitePart E s p.1),
            ofFinite E s' (adelicUnitaryGroup.finitePart E s' p.2)) f) := by
  -- Split `p` into its finite and its real part, which act on `f` and on `v` respectively.
  obtain ⟨g, h⟩ := p
  conv_lhs => rw [← ofFinite_finitePart_mul_ofInfinite_infinitePart g,
    ← ofFinite_finitePart_mul_ofInfinite_infinitePart h, ← Prod.mk_mul_mk, map_mul,
    mul_apply_eq_comp, W.pairWeilRep_ofInfinite_realIntegrated a b h₄ h₇ ha hb,
    pairWeilRep_ofFinite_realIntegrated]

end Tensor

/-- **Levels of finite data**: for `f` in the finite part of the space of data, there are open
subgroups `K`, `K′` of the finite unitary groups with `ω_{a,b}((1, k), (1, k′)) f = f` for all
`k ∈ K`, `k′ ∈ K′`. -/
theorem exists_openSubgroup_pairWeilRep_ofFinite_eq_self {f : W.spaceOfData (pairSigns s' s)}
    (hf : f ∈ W.finitePart (pairSigns s' s)) :
    ∃ (K : OpenSubgroup (finiteAdelicUnitaryGroup E n))
      (K' : OpenSubgroup (finiteAdelicUnitaryGroup E n')), ∀ k ∈ K, ∀ k' ∈ K',
        W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k') f = f := by
  -- The finite points, as a continuous homomorphism into `G(s) × G(s′)`.
  let φ : finiteAdelicUnitaryGroup E n × finiteAdelicUnitaryGroup E n' →ₜ*
      adelicUnitaryGroup E s × adelicUnitaryGroup E s' :=
    ContinuousMonoidHom.prodMap ⟨ofFinite E s, continuous_ofFinite s⟩
      ⟨ofFinite E s' , continuous_ofFinite s'⟩
  -- Near `1` the character of the pair kills every subgroup (no small subgroups of `ℂˣ`).
  obtain ⟨N, hN, hNker⟩ := ((pairCharacter s s' a b).comp φ).exists_mem_nhds_one_forall_le_ker
  -- Near `1` the Weil operator of the finite point `x ↦ h x g⁻¹` fixes `f`.
  have hfix : ∀ᶠ q in 𝓝 (1 : finiteAdelicUnitaryGroup E n × finiteAdelicUnitaryGroup E n'),
      W.dataWeilRep (pairSigns s' s) h₄ h₇
        (ofFinite E _ (adelicUnitaryGroup.finitePart E _ (onHom E s s' (φ q)))) f = f := by
    have hc : Continuous fun q ↦
        adelicUnitaryGroup.finitePart E (pairSigns s' s) (onHom E s s' (φ q)) := by
      fun_prop
    exact hc.tendsto' 1 1 (by simp) |>.eventually
      (W.eventually_dataWeilRep_ofFinite_eq_self h₄ h₇ hf)
  -- A product of principal levels lies in both neighbourhoods.
  obtain ⟨⟨M, M'⟩, ⟨hM, hM'⟩, hMM'⟩ :=
    ((hasBasis_nhds_one_principalUnitaryLevel E n).prod
      (hasBasis_nhds_one_principalUnitaryLevel E n')).mem_iff.1
      (by rw [← nhds_prod_eq]; exact Filter.inter_mem hN hfix)
  have hMM'' : ∀ q ∈ (principalUnitaryLevel E n M).prod (principalUnitaryLevel E n' M'),
      q ∈ N ∧ W.dataWeilRep (pairSigns s' s) h₄ h₇
        (ofFinite E _ (adelicUnitaryGroup.finitePart E _ (onHom E s s' (φ q)))) f = f :=
    fun q hq ↦ hMM' (Set.mk_mem_prod (Subgroup.mem_prod.1 hq).1 (Subgroup.mem_prod.1 hq).2)
  refine ⟨⟨_, isOpen_principalUnitaryLevel hM⟩, ⟨_, isOpen_principalUnitaryLevel hM'⟩,
    fun k hk k' hk' ↦ ?_⟩
  have hkk' : (k, k') ∈ (principalUnitaryLevel E n M).prod (principalUnitaryLevel E n' M') :=
    Subgroup.mem_prod.2 ⟨hk, hk'⟩
  have hker : pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') = 1 :=
    hNker _ (fun q hq ↦ (hMM'' q hq).1) hkk'
  -- Both facts are stated at `φ (k, k')`, which is `((1, k), (1, k′))` by definition.
  have hfk : W.dataWeilRep (pairSigns s' s) h₄ h₇ (ofFinite E _ (adelicUnitaryGroup.finitePart E _
      (onHom E s s' (ofFinite E s k, ofFinite E s' k')))) f = f := (hMM'' _ hkk').2
  have h := ofFinite_finitePart_mul_ofInfinite_infinitePart (onHom E s s' (φ (k, k')))
  -- `φ (k, k')` is `((1, k), (1, k′))` by the definition of `φ`.
  rw [show φ (k, k') = (ofFinite E s k, ofFinite E s' k') from rfl, infinitePart_onHom_ofFinite,
    map_one, mul_one] at h
  rw [pairWeilRep_apply, ← h, hfk, hker, Units.val_one, one_smul]

end WeilData

end TauCeti
