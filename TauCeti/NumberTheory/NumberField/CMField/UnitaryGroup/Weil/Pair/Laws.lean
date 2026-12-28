/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn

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
* `TauCeti.WeilData.pairWeilRep_ofFinite_realIntegrated`,
  `TauCeti.WeilData.pairWeilRep_ofInfinite_realIntegrated`: finite points act on `f`, and real
  points act on `v` by `ω_∞`.
* `TauCeti.WeilData.pairWeilRep_ofInfinite_one_realIntegrated`: the same for real points of the
  second group alone, without a weight of `b`.
* `TauCeti.WeilData.pairWeilRep_realIntegrated`: the tensor law above.
* `TauCeti.WeilData.pairWeilRep_projOn`: `ω_{a,b}(g, h)` commutes with `P^A` when `g_f` and `h_f`
  are integral on `A`.
* `TauCeti.WeilData.exists_openSubgroup_pairWeilRep_ofFinite_eq_self`: levels of finite data.
* `TauCeti.WeilData.pairWeilRep_ofFinite_eq_smul_of_projOn_eq`: for `k, k′ ∈ K₀` equal to `1`
  outside `S ∪ conj S` and `P^S f = f`, `ω_{a,b}((1, k), (1, k′)) f = a(det k′) b(det k)⁻¹ · f`.

## Attribution

Ported from `New.pairWeil_integrated`, `New.pairWeil_integrated_fin`,
`New.pairWeil_integrated_all` and `New.exists_level_pairWeil` in
`src/Lib/Weil/DualPair/WeilAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the weights are a class `HasWeight` of
the characters, with a tame part; here they are a hypothesis on the ideles with trivial finite
part, which is all that the real points see.

`TauCeti.WeilData.pairWeilRep_ofFinite_eq_smul_of_projOn_eq` is ported from
`New.pairWeil_eq_smul_of_projOn_eq` in `grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f`, Apache 2.0, Copyright 2026 Anthropic,
PBC).
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix Filter Topology
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

open adelicUnitaryGroup

section Components

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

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
  -- `Φ_w` is a ring homomorphism, so it commutes with Kronecker products and transposes.
  rw [Matrix.map_kronecker, Matrix.transpose_map]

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

end Components

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  (a b : normOneAutomorphicCharacters E)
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
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smul, ← ofFinite_finitePart_onHom_ofFinite,
    dataWeilRep_ofFinite_realIntegrated]

variable {γ γ' : InfinitePlace E → ℤ}

/-- Real points `x`, `y` act through the Fock vector if `a` has weight `γ` and `b` takes the value
of the weight character of `γ′` at the determinant of `x`, the only point where it is evaluated. -/
private theorem pairWeilRep_ofInfinite_realIntegrated_of_apply_det_eq
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s')
    (hb : (b.val (det E s (ofInfinite E s x)) : ℂ) =
      Φ.normOneWeightCharacter γ' (det E s (ofInfinite E s x)))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (ofInfinite E s x, ofInfinite E s' y)
        (W.realIntegrated (pairSigns s' s) v f) =
      W.realIntegrated (pairSigns s' s) (realPairWeil Φ s s' γ γ' (x, y) v) f := by
  -- The operator: the real part of `x ↦ h x g⁻¹` has the actions `x ↦ y_w x x_w⁻¹` as blocks.
  have hop : fockBlockUnitary Φ (pairSigns s' s)
      (infinitePart E _ (onHom E s s' (ofInfinite E s x, ofInfinite E s' y))) =
        Fock.piPairHom s' s (InfinitePlace E)
          (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) := by
    simp [fockBlockUnitary_infinitePart_onHom]
  -- The scalar: the determinant of `y` has trivial finite part, so there `a` is the weight
  -- character of `γ`, and `b` is that of `γ′` at the determinant of `x`; both scalars are
  -- `∏_w det(Φ_w y_w)^{γ_w} · (det(Φ_w x_w)^{γ′_w})⁻¹`.
  have hχ : (pairCharacter s s' a b (ofInfinite E s x, ofInfinite E s' y) : ℂ) =
      Fock.piPairCharacter s' s (InfinitePlace E) γ (-γ')
        (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) := by
    rw [pairCharacter_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      ha _ (by simp), hb,
      CMType.coe_normOneWeightCharacter_det_ofInfinite,
      CMType.coe_normOneWeightCharacter_det_ofInfinite]
    simp [Fock.piPairCharacter_apply, Fock.pairCharacter_apply, coe_fockUnitaryAt, _root_.zpow_neg,
      Finset.prod_mul_distrib]
  -- The finite part of `x ↦ h x g⁻¹` is `1`, so `ω_{a,b}` acts on `v` alone.
  rw [pairWeilRep_apply, dataWeilRep_realIntegrated, hop, hχ, realPairWeil_apply,
    Fock.piPairWeil_def]
  simp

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
      W.realIntegrated (pairSigns s' s) (realPairWeil Φ s s' γ γ' (x, y) v) f :=
  W.pairWeilRep_ofInfinite_realIntegrated_of_apply_det_eq a b h₄ h₇ ha x y (hb _ (by simp)) v f

/-- **Real points of the second group act through the Fock vector**: suppose `a` has weight `γ`.
Then for a real point `y`, `ω_{a,b}((1, 1), (y, 1))(v ⊗ f) = (ω_∞(1, y) v) ⊗ f`, with `ω_∞` the
real Weil action of the pair with weights `γ` and any `γ′`: the character `b` and its weight do
not see the trivial first point. -/
theorem pairWeilRep_ofInfinite_one_realIntegrated
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (γ' : InfinitePlace E → ℤ) (y : infiniteAdelicUnitaryGroup E s')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (ofInfinite E s 1, ofInfinite E s' y)
        (W.realIntegrated (pairSigns s' s) v f) =
      W.realIntegrated (pairSigns s' s) (realPairWeil Φ s s' γ γ' (1, y) v) f :=
  W.pairWeilRep_ofInfinite_realIntegrated_of_apply_det_eq a b h₄ h₇ ha 1 y (by simp) v f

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
      ⟨ofFinite E s', continuous_ofFinite s'⟩
  -- Near `1` the character of the pair kills every subgroup (no small subgroups of `ℂˣ`).
  obtain ⟨N, hN, hNker⟩ := ((pairCharacter s s' a b).comp φ).exists_mem_nhds_one_forall_le_ker
  -- Near `1` the Weil operator of the finite point `x ↦ h x g⁻¹` fixes `f`.
  have hfix : ∀ᶠ q in 𝓝 (1 : finiteAdelicUnitaryGroup E n × finiteAdelicUnitaryGroup E n'),
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (onHom E s s' (ofFinite E s q.1, ofFinite E s' q.2)) f =
        f := by
    have hc : Continuous fun q : finiteAdelicUnitaryGroup E n × finiteAdelicUnitaryGroup E n' ↦
        adelicUnitaryGroup.finitePart E (pairSigns s' s)
          (onHom E s s' (ofFinite E s q.1, ofFinite E s' q.2)) := by
      fun_prop
    exact (hc.tendsto' 1 1 (by simp [Prod.mk_one_one]) |>.eventually
      (W.eventually_dataWeilRep_ofFinite_eq_self h₄ h₇ hf)).mono fun q hq ↦ by
        rwa [ofFinite_finitePart_onHom_ofFinite] at hq
  -- A product of principal levels lies in both neighbourhoods.
  obtain ⟨⟨M, M'⟩, ⟨hM, hM'⟩, hMM'⟩ :=
    ((hasBasis_nhds_one_principalUnitaryLevel E n).prod_nhds
      (hasBasis_nhds_one_principalUnitaryLevel E n')).mem_iff.1 (Filter.inter_mem hN hfix)
  refine ⟨⟨_, isOpen_principalUnitaryLevel hM⟩, ⟨_, isOpen_principalUnitaryLevel hM'⟩,
    fun k hk k' hk' ↦ ?_⟩
  have hkk' : (k, k') ∈ (principalUnitaryLevel E n M).prod (principalUnitaryLevel E n' M') :=
    Subgroup.mem_prod.2 ⟨hk, hk'⟩
  have hker : pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k') = 1 := by
    simpa [φ] using hNker _ (fun q hq ↦ (hMM' hq).1) hkk'
  rw [pairWeilRep_apply, hker, Units.val_one, one_smul]
  exact (hMM' hkk').2

/-- If `g ∈ G(s)` and `h ∈ G(s′)` have finite parts integral on `A`, then `ω_{a,b}(g, h)` commutes
with `P^A`. -/
theorem pairWeilRep_projOn {A : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 E))}
    {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n A)
    (hh : adelicUnitaryGroup.finitePart E s' h ∈ finiteAdelicUnitaryGroup.integralOn E n' A)
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (g, h) (W.projOn (pairSigns s' s) A f) =
      W.projOn (pairSigns s' s) A (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smul,
    W.dataWeilRep_projOn h₄ h₇ (finitePart_onHom_mem_integralOn hg hh) f]

/-- **Integral pairs on the image of a vacuum projection.** Let `k ∈ K₀ ⊆ G_f(n)` and
`k′ ∈ K₀ ⊆ G_f(n′)` be equal to `1` outside `S ∪ conj S`, and `P^S f = f`. Then, for the finite
points `g = (1, k)` and `h = (1, k′)`, `ω_{a,b}(g, h) f = a(det h) b(det g)⁻¹ · f`. -/
theorem pairWeilRep_ofFinite_eq_smul_of_projOn_eq {S : Set (HeightOneSpectrum (𝓞 E))}
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ integralAdelicUnitaryGroup E n)
    (hkS : k ∈ finiteAdelicUnitaryGroup.supportedOn E n
      (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n')
    (hk'S : k' ∈ finiteAdelicUnitaryGroup.supportedOn E n'
      (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn _ S f = f) :
    W.pairWeilRep s s' a b h₄ h₇
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') f =
      (pairCharacter s s' a b
        (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E s' k') : ℂ) • f := by
  rw [pairWeilRep_apply, ← adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite,
    W.dataWeilRep_ofFinite_eq_self h₄ h₇
      (adelicUnitaryGroup.finitePart_onHom_mem_supportedOn
        (by rwa [adelicUnitaryGroup.finitePart_ofFinite])
        (by rwa [adelicUnitaryGroup.finitePart_ofFinite]))
      (adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup hk hk') hf]

end WeilData

end TauCeti
