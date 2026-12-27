/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.HNFiltration
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.CategoryTheory.GrothendieckGroup.SubobjectChain
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Instances.Real.RationalRange

/-!
# Noetherian hearts for weak stability functions

Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, *Stability conditions in families*, Lemma 14.8,
in the abelian category of the heart. We use the ascending chain formulation of Noetherian
torsion for the zero-charge Serre class (Remark 14.7). The rational charge factors through a
finitely generated group, so both coordinates have discrete image.

An infinite strictly increasing chain gives one in a quotient with purely real charges, since
the imaginary parts take only finitely many values. For a real-charge subobject of `X`, the
quotient has the same imaginary part as `X` and all its factors have slope at least `μ⁻(X)`.
This bounds the real part of the quotient above, hence that of the subobject below. A second
pass to a quotient gives a strict chain of zero-charge subobjects, a contradiction.
-/

public section

open TauCeti CategoryTheory Limits

universe w v u

namespace CategoryTheory.WeakStabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (W : WeakStabilityFunction C) {X : C}

/-- If the object and its quotient admit filtrations and the subobject has real charge, that
charge lies between `Re Z(X) + b Im Z(X)` and zero for any finite `b ≤ μ⁻(X)`. -/
theorem re_centralCharge_mem_Icc_of_im_eq_zero (F : W.HNFiltration X) (A : Subobject X)
    (G : W.HNFiltration (cokernel A.arrow)) {b : ℝ} (hb : (b : WithTop ℝ) ≤ W.muMinus X)
    (hA : (W.centralCharge (AbelianK0.of (A : C))).im = 0) :
    (W.centralCharge (AbelianK0.of (A : C))).re ∈
      Set.Icc ((W.centralCharge (AbelianK0.of X)).re +
        b * (W.centralCharge (AbelianK0.of X)).im) 0 := by
  have hq := W.coe_le_slope_iff.mp
    (hb.trans ((W.muMinus_le_of_epi F (cokernel.π A.arrow)).trans (W.muMinus_le_slope G)))
  constructor
  · rw [AbelianK0.of_eq_add_of_cokernel A.arrow, map_add, Complex.add_re, Complex.add_im,
      hA, zero_add]
    linarith
  · have h := (W.coe_le_slope_iff (X := (A : C)) (b := 0)).mp
      (by rw [W.slope_eq_top_iff.mpr hA]; exact le_top)
    simpa using h

/-- Under the Harder–Narasimhan property, discrete real and imaginary parts and the ascending
chain condition on zero-charge subobjects imply that every object is Noetherian. -/
theorem isNoetherianObject_of_discreteTopology (hW : W.HasHNProperty)
    (him : DiscreteTopology (Complex.imAddGroupHom.comp W.centralCharge).range)
    (hre : DiscreteTopology (Complex.reAddGroupHom.comp W.centralCharge).range)
    (hzero : ∀ (Y : C) (f : ℕ → Subobject Y), (∀ n, W.zeroCharge (f n : C)) → ¬ StrictMono f)
    (X : C) : IsNoetherianObject X := by
  refine (isNoetherianObject_iff_not_strictMono X).mpr fun f hf ↦ ?_
  let I := (Complex.imAddGroupHom.comp W.centralCharge).range
  have hfin := I.finite_preimage_coe_of_isCompact
    (isCompact_Icc (a := 0) (b := (W.centralCharge (AbelianK0.of X)).im))
  obtain ⟨k, g, hg, hg₀⟩ := AbelianK0.exists_strictMono_subobject_map_eq_zero
    (Complex.imAddGroupHom.comp W.centralCharge) hf (by
      refine (hfin.image Subtype.val).subset ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨_, AbelianK0.of (f n : C), rfl⟩, ⟨W.im_centralCharge_nonneg _, ?_⟩, rfl⟩
      rw [AbelianK0.of_eq_add_of_cokernel (f n).arrow, map_add, Complex.add_im]
      exact le_add_of_nonneg_right (W.im_centralCharge_nonneg _))
  let Y := cokernel (f k).arrow
  let R := (Complex.reAddGroupHom.comp W.centralCharge).range
  obtain ⟨F⟩ := hW.nonempty_hnFiltration Y
  have hb := WithTop.coe_untopD_le (W.muMinus Y) 0
  have hr := R.finite_preimage_coe_of_isCompact (isCompact_Icc
    (a := (W.centralCharge (AbelianK0.of Y)).re +
      (W.muMinus Y).untopD 0 * (W.centralCharge (AbelianK0.of Y)).im) (b := 0))
  obtain ⟨_, j, hj, hj₀⟩ := AbelianK0.exists_strictMono_subobject_map_eq_zero W.centralCharge hg (by
    refine (hr.image fun r : R ↦ ((r : ℝ) : ℂ)).subset ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨G⟩ := hW.nonempty_hnFiltration (cokernel (g n).arrow)
    have hn : (W.centralCharge (AbelianK0.of (g n : C))).im = 0 := hg₀ n
    refine ⟨⟨_, AbelianK0.of (g n : C), rfl⟩,
      W.re_centralCharge_mem_Icc_of_im_eq_zero F (g n) G hb hn, ?_⟩
    simpa [hn] using Complex.re_add_im (W.centralCharge (AbelianK0.of (g n : C))))
  exact hzero _ j (fun n ↦ W.zeroCharge_def.mpr (hj₀ n)) hj

/-- **Noetherian hearts** (Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, Lemma 14.8).
A weak stability function with the Harder–Narasimhan property and rational charge through a
finitely generated group makes every object Noetherian if the zero-charge subobjects of every
object satisfy the ascending chain condition. -/
theorem isNoetherianObject_of_rational_charge (hW : W.HasHNProperty)
    {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] (v : AbelianK0 C →+ Λ) (Z : Λ →+ ℂ)
    (hv : W.centralCharge = Z.comp v)
    (hZ : ∀ x, ∃ q r : ℚ, Z x = (q : ℂ) + (r : ℂ) * Complex.I)
    (hzero : ∀ (Y : C) (f : ℕ → Subobject Y), (∀ n, W.zeroCharge (f n : C)) → ¬ StrictMono f)
    (X : C) : IsNoetherianObject X := by
  have : IsAddFG Λ := Module.Finite.iff_addGroup_fg.mp inferInstance
  have h (p : ℂ →+ ℝ) (hp : ∀ x, ∃ q : ℚ, p (Z x) = q) :
      DiscreteTopology (p.comp W.centralCharge).range := by
    rw [hv, ← AddMonoidHom.comp_assoc, AddMonoidHom.range_comp]
    have hd := (p.comp Z).range.discreteTopology_of_forall_rat (by
      rintro _ ⟨x, rfl⟩
      exact hp x)
    exact hd.of_subset (v.range.map_le_range (p.comp Z))
  refine W.isNoetherianObject_of_discreteTopology hW (h _ ?_) (h _ ?_) hzero X
  · intro x
    obtain ⟨q, r, hx⟩ := hZ x
    exact ⟨r, by simp [hx]⟩
  · intro x
    obtain ⟨q, r, hx⟩ := hZ x
    exact ⟨q, by simp [hx]⟩

end CategoryTheory.WeakStabilityFunction
