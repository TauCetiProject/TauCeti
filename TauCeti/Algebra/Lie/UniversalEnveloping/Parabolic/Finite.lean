/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Parabolic.Graded
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Reductive.Centralizer
import TauCeti.Algebra.Lie.Reductive.ChevalleyRestriction
import TauCeti.Algebra.Lie.Reductive.Toral
import TauCeti.Algebra.Lie.Subalgebra.Cartan.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Center
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Product
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration
import TauCeti.RingTheory.Finiteness.Comp

/-!
# Finiteness of the relative Harish-Chandra homomorphism

Let `𝔤` be a finite-dimensional reductive Lie algebra over an algebraically closed field of
characteristic zero, graded by `ℤ` through the eigenvalues of `ad h` for an element `h`. Its piece
`𝔪` of degree zero is a Levi subalgebra of the parabolic subalgebra of nonnegative degrees. This
file proves that the relative Harish-Chandra homomorphism `Z(U(𝔤)) → Z(U(𝔪))`
(`TauCeti.gradedCenterHom`) makes `Z(U(𝔪))` a finite module over `Z(U(𝔤))`.

It follows that finiteness under the centre of the enveloping algebra, one of the conditions
defining automorphic forms, passes from a vector of a `𝔤`-module to its image in an `𝔪`-module on
which the nilradical acts trivially.

## Strategy

The associated graded map of the relative Harish-Chandra homomorphism is the map of invariants
`S(𝔤)^𝔤 → S(𝔪)^𝔪` induced by the projection `𝔤 → 𝔪`. A filtered argument shows that the former is
finite when the latter is. For the latter, `𝔤` and `𝔪` have a common Cartan subalgebra, and by
Chevalley's restriction theorem `S(𝔪)^𝔪` embeds into the symmetric algebra of the Cartan
subalgebra, which is a finite module over the Noetherian ring `S(𝔤)^𝔤`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.finite_parabolicCenterHom`: a relative Harish-Chandra
  homomorphism is finite if the map of invariants `S(L)^L → S(M)^M` is.
* `TauCeti.hasCentralRadical_gradedLevi`: the Levi subalgebra `𝔪` is reductive.
* `TauCeti.finite_gradedCenterHom`: `Z(U(𝔪))` is a finite module over `Z(U(𝔤))`.
* `TauCeti.isCenterFinite_gradedLevi`: finiteness under the centre passes to `𝔪`.

## References

* Harish-Chandra, *Automorphic Forms on Semisimple Lie Groups*, Lecture Notes in Math. 62 (1968),
  for the finiteness of the centre of a Levi subalgebra and its use for constant terms.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §§7.3–7.4.
-/

public section

namespace TauCeti

namespace UniversalEnvelopingAlgebra

/-! ### Finiteness from the associated graded map -/

section General

open _root_.TauCeti.SymmetricAlgebra

variable {R L M : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieRing M] [LieAlgebra R M] {A B : LieSubalgebra R L}
  [Module.Free R A] [Module.Free R B]
  (hAB : IsCompl A.toSubmodule B.toSubmodule) (q : B →ₗ⁅R⁆ M)
  (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A)

/-- The symmetrization of `σ(a) g` and the product of the relative Harish-Chandra homomorphism at
the symmetrization of `a` with the symmetrization of `g` have the same leading term. -/
private theorem lieInvariantsCenterEquiv_mul_sub_mem {i j : ℕ} {a : lieInvariants R L L}
    (ha : (a : SymmetricAlgebra R L) ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R L) i)
    {g : lieInvariants R M M}
    (hg : (g : SymmetricAlgebra R M) ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R M) j) :
    lieInvariantsCenterEquiv R M (parabolicInvariantsHom hAB q hq a * g) -
        parabolicCenterHom hAB q hq (lieInvariantsCenterEquiv R L a) *
          lieInvariantsCenterEquiv R M g ∈
      centerPBWFiltrationPrevious R M (i + j) := by
  have h₁ := pbwSymmetrizationMap_mul_sub_mem_pbwFiltrationPrevious R M
    (map_mem_wordFiltration (parabolicSymbolMap hAB q) ha) hg
  have h₂ := mul_mem_pbwFiltrationPrevious_left R M
    (parabolicProjection_pbwSymmetrizationMap_sub_mem_pbwFiltrationPrevious hAB q ha)
    (pbwSymmetrizationMap_mem_pbwFiltration R M hg)
  rw [mem_centerPBWFiltrationPrevious]
  convert sub_mem h₁ h₂ using 1
  simp [sub_mul]

omit [Algebra ℚ R] in
/-- Finitely many generators of the module of invariants may be taken homogeneous. -/
private theorem exists_finite_homogeneous_span_lieInvariants_eq_top {S : Type*} [Semiring S]
    [Module S (lieInvariants R M M)] [Module.Finite S (lieInvariants R M M)] :
    ∃ T : Set (lieInvariants R M M), T.Finite ∧ Submodule.span S T = ⊤ ∧
      ∀ g ∈ T, ∃ d, (g : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M d := by
  let 𝓝 (n : ℕ) : Submodule R (lieInvariants R M M) :=
    (homogeneousSubmodule R M n).comap (lieInvariants R M M).val.toLinearMap
  let _ : DirectSum.Decomposition 𝓝 :=
    TauCeti.DirectSum.Decomposition.restrict (homogeneousSubmodule R M) 𝓝 (lieInvariants R M M).val
      Subtype.val_injective (fun _ _ ↦ Iff.rfl) fun n p ↦
        ⟨⟨_, decompose_mem_lieInvariants p.property n⟩, rfl⟩
  obtain ⟨G, hG, hspan⟩ := GradedModule.exists_finset_homogeneous_span (B := S) 𝓝
  refine ⟨_, Set.finite_range _, hspan, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact ⟨_, hG _ g.property⟩

omit [Algebra ℚ R] in
variable (R M) in
/-- The component of degree `n` of an invariant. -/
private noncomputable def invariantsComponent (n : ℕ) :
    lieInvariants R M M →ₗ[R] lieInvariants R M M where
  toFun p := ⟨_, decompose_mem_lieInvariants p.property n⟩
  map_add' p q := Subtype.ext (by simp)
  map_smul' r p := Subtype.ext (by simp [DirectSum.smul_apply])

omit [Algebra ℚ R] in
private theorem coe_invariantsComponent (n : ℕ) (p : lieInvariants R M M) :
    (invariantsComponent R M n p : SymmetricAlgebra R M) =
      DirectSum.decompose (homogeneousSubmodule R M) (p : SymmetricAlgebra R M) n :=
  (rfl)

/-- The symmetrization of the component of degree `n` of `σ(a) g`, for `g` homogeneous, is a
multiple of the symmetrization of `g` up to PBW degree below `n`. -/
private theorem exists_lieInvariantsCenterEquiv_decompose_sub_mem (a : lieInvariants R L L)
    {g : lieInvariants R M M} {d : ℕ}
    (hg : (g : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M d) (n : ℕ) :
    ∃ b : Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L),
      lieInvariantsCenterEquiv R M
          (invariantsComponent R M n (parabolicInvariantsHom hAB q hq a * g)) -
        parabolicCenterHom hAB q hq b * lieInvariantsCenterEquiv R M g ∈
      centerPBWFiltrationPrevious R M n := by
  rcases le_or_gt d n with hd | hd
  · let b : lieInvariants R L L := ⟨_, decompose_mem_lieInvariants a.property (n - d)⟩
    refine ⟨lieInvariantsCenterEquiv R L b, ?_⟩
    have hb : invariantsComponent R M n (parabolicInvariantsHom hAB q hq a * g) =
        parabolicInvariantsHom hAB q hq b * g := Subtype.ext <| by
      rw [coe_invariantsComponent, MulMemClass.coe_mul,
        DirectSum.coe_decompose_mul_of_right_mem_of_le _ hg hd]
      simp [b, _root_.SymmetricAlgebra.map_decompose]
    have h := lieInvariantsCenterEquiv_mul_sub_mem hAB q hq (a := b)
      (Algebra.range_pow_le_wordFiltration _ _ (SetLike.coe_mem _))
      (Algebra.range_pow_le_wordFiltration _ _ hg)
    rwa [← hb, Nat.sub_add_cancel hd] at h
  · refine ⟨0, ?_⟩
    have hb : invariantsComponent R M n (parabolicInvariantsHom hAB q hq a * g) = 0 := by
      refine Subtype.ext ?_
      rw [coe_invariantsComponent, MulMemClass.coe_mul,
        DirectSum.coe_decompose_mul_of_right_mem_of_not_le _ hg hd.not_ge, ZeroMemClass.coe_zero]
    rw [hb]
    simp

/-- Let `T` be a set of homogeneous invariants and `p` a combination of elements of `T` with
coefficients `σ(a)`. A submodule over `Z(U(L))` which contains the symmetrizations of the elements
of `T` and the central elements of PBW degree below `n` contains the symmetrization of the component
of degree `n` of `σ(a) p`. -/
private theorem lieInvariantsCenterEquiv_component_mem {T : Set (lieInvariants R M M)}
    (hT : ∀ g ∈ T, ∃ d, (g : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M d) (n : ℕ) :
    let _ := (parabolicInvariantsHom hAB q hq).toAlgebra
    let _ := (parabolicCenterHom hAB q hq).toAlgebra
    let Y := Submodule.span (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L))
      (lieInvariantsCenterEquiv R M '' T)
    (∀ z ∈ centerPBWFiltrationPrevious R M n, z ∈ Y) →
      ∀ p ∈ Submodule.span (lieInvariants R L L) T, ∀ a : lieInvariants R L L,
        lieInvariantsCenterEquiv R M
          (invariantsComponent R M n (parabolicInvariantsHom hAB q hq a * p)) ∈ Y := by
  intro _ _ Y hprev p hp
  induction hp using Submodule.span_induction with
  | mem g hg =>
    intro a
    obtain ⟨d, hd⟩ := hT g hg
    obtain ⟨b, hb⟩ := exists_lieInvariantsCenterEquiv_decompose_sub_mem hAB q hq a hd n
    have h := add_mem (hprev _ hb)
      (Y.smul_mem b (Submodule.subset_span (Set.mem_image_of_mem _ hg)))
    rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, sub_add_cancel] at h
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [mul_add, map_add, map_add]
    exact add_mem (hx a) (hy a)
  | smul b x _ hx =>
    intro a
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← mul_assoc, ← map_mul]
    exact hx (a * b)

/-- **The relative Harish-Chandra homomorphism is finite if its associated graded map is.** -/
theorem finite_parabolicCenterHom (h : (parabolicInvariantsHom hAB q hq).Finite) :
    (parabolicCenterHom hAB q hq).Finite := by
  let _ := (parabolicInvariantsHom hAB q hq).toAlgebra
  let _ := (parabolicCenterHom hAB q hq).toAlgebra
  have : Module.Finite (lieInvariants R L L) (lieInvariants R M M) := h
  obtain ⟨T, hT, hspan, hhom⟩ := exists_finite_homogeneous_span_lieInvariants_eq_top
    (R := R) (M := M) (S := lieInvariants R L L)
  let Y := Submodule.span (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L))
    (lieInvariantsCenterEquiv R M '' T)
  suffices H : ∀ n, ∀ p : lieInvariants R M M,
      (p : SymmetricAlgebra R M) ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R M) n →
        lieInvariantsCenterEquiv R M p ∈ Y by
    have : Module.Finite (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L))
        (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R M)) := by
      refine ⟨Submodule.fg_def.2 ⟨_, hT.image (lieInvariantsCenterEquiv R M), ?_⟩⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨n, hn⟩ := exists_mem_centerPBWFiltration R M z
      rw [← (lieInvariantsCenterEquiv R M).apply_symm_apply z] at hn ⊢
      exact H n _ (lieInvariantsCenterEquiv_mem_centerPBWFiltration_iff R M |>.1 hn)
    exact this
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  have hprev {z} (hz : z ∈ centerPBWFiltrationPrevious R M n) : z ∈ Y := by
    cases n with
    | zero => simp_all
    | succ n =>
      rw [centerPBWFiltrationPrevious_succ] at hz
      rw [← (lieInvariantsCenterEquiv R M).apply_symm_apply z] at hz ⊢
      exact ih n n.lt_succ_self _ (lieInvariantsCenterEquiv_mem_centerPBWFiltration_iff R M |>.1 hz)
  intro p hp
  have h := pbwSymmetrizationMap_mem_pbwFiltrationPrevious R M
    (sub_decompose_mem_wordFiltrationPrevious hp)
  rw [← sub_add_cancel p (invariantsComponent R M n p), map_add]
  refine add_mem (hprev ?_) ?_
  · simpa [mem_centerPBWFiltrationPrevious, coe_invariantsComponent] using h
  · simpa using lieInvariantsCenterEquiv_component_mem hAB q hq hhom n (fun _ hz ↦ hprev hz) p
      (hspan ▸ Submodule.mem_top) 1

end General

end UniversalEnvelopingAlgebra

open _root_.LieAlgebra _root_.LieModule
open scoped TensorProduct

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]

/-! ### Restriction to a Cartan subalgebra shared with a subalgebra -/

section Cartan

local notation "𝒮" => _root_.SymmetricAlgebra K
local notation "ιₛ" => _root_.SymmetricAlgebra.ι K

/-- The elements on which the restriction to a Cartan subalgebra vanishes are spanned by brackets
with the Cartan subalgebra. -/
private theorem mem_span_lie_of_killingCartanProjection_eq_zero
    (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra] {x : derivedSeries K L 1}
    (hx : killingCartanProjection H x = 0) :
    x ∈ Submodule.span K
      {y | ∃ c : H, ∃ d : derivedSeries K L 1, ⁅(c : derivedSeries K L 1), d⁆ = y} := by
  obtain ⟨c, d, hc, hd, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 H.isCompl_toSubmodule_posFittingComp.codisjoint x
  have hc0 : c = 0 := by
    have h := killingCartanProjection_coe H ⟨c, hc⟩
    rw [map_add, killingCartanProjection_eq_zero_of_mem_posFittingComp hd, add_zero] at hx
    exact congrArg Subtype.val (h.symm.trans hx)
  rw [hc0, zero_add]
  have h1 := (posFittingComp_le_iInf_lowerCentralSeries K H _).trans (iInf_le _ 1) hd
  rw [lowerCentralSeries_succ, lowerCentralSeries_zero, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨c, -, d, -, rfl⟩
  exact ⟨c, d, rfl⟩

/-- The restriction to a Cartan subalgebra vanishes on brackets with the Cartan subalgebra. -/
private theorem reductiveCartanRestriction_ι_lie (H : LieSubalgebra K (derivedSeries K L 1))
    [H.IsCartanSubalgebra] {c : L} (hc : derivedSeriesProj K L c ∈ H) (x : L) :
    reductiveCartanRestriction H (ιₛ L ⁅c, x⁆) = 0 := by
  have h : centerDerivedEquiv K L ⁅c, x⁆ =
      (0, ⁅derivedSeriesProj K L c, derivedSeriesProj K L x⁆) := by
    rw [LieEquiv.map_lie, derivedSeriesProj_apply, derivedSeriesProj_apply]
    refine Prod.ext ?_ rfl
    exact trivial_lie_zero _ _ _ _
  have h0 := killingCartanProjection_lie (H := H) (χ := 0) (x := derivedSeriesProj K L c)
    (fun h ↦ by
      rw [LinearMap.zero_apply, zero_smul]
      exact LieSubalgebra.lie_eq_zero_of_mem (H := H) h.property hc) (derivedSeriesProj K L x)
  rw [reductiveCartanRestriction_ι, h, h0]
  simp

variable {S : LieSubalgebra K L} [HasCentralRadical K S]

/-- Let `p : L → S` be an `S`-equivariant projection onto a subalgebra `S` containing the
preimage of a Cartan subalgebra `H` of `[L, L]`. Then `p` followed by the restriction to the Cartan
subalgebra of `[S, S]` with the same preimage vanishes where the restriction to `H` does. -/
private theorem reductiveCartanRestriction_ι_proj_eq_zero
    {H : LieSubalgebra K (derivedSeries K L 1)} [H.IsCartanSubalgebra]
    {H' : LieSubalgebra K (derivedSeries K S 1)} [H'.IsCartanSubalgebra]
    (hS : H.comap (derivedSeriesProj K L) ≤ S)
    (hH' : H'.comap (derivedSeriesProj K S) = (H.comap (derivedSeriesProj K L)).comap S.incl)
    {p : L →ₗ[K] S} (hpl : ∀ (s : S) (x : L), p ⁅(s : L), x⁆ = ⁅s, p x⁆)
    {d : derivedSeries K L 1} (hd : killingCartanProjection H d = 0) :
    reductiveCartanRestriction H' (ιₛ S (p d)) = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker
    ((reductiveCartanRestriction H').toLinearMap ∘ₗ ιₛ S ∘ₗ p ∘ₗ
      (derivedSeries K L 1).toSubmodule.subtype))).2 ?_
    (mem_span_lie_of_killingCartanProjection_eq_zero H hd)
  rintro _ ⟨c, d, rfl⟩
  have hc : ((c : derivedSeries K L 1) : L) ∈ H.comap (derivedSeriesProj K L) := by
    rw [LieSubalgebra.mem_comap, derivedSeriesProj_derivedSeries]
    exact c.property
  have hc' : (⟨_, hS hc⟩ : S) ∈ H'.comap (derivedSeriesProj K S) := hH' ▸ hc
  have h := reductiveCartanRestriction_ι_lie H' hc' (p d)
  rwa [← hpl] at h

/-- In the situation of `reductiveCartanRestriction_ι_proj_eq_zero`, the two restrictions to Cartan
subalgebras are intertwined by the projection `S(L) → S(S)` and a surjective algebra
homomorphism. -/
private theorem exists_algHom_comp_reductiveCartanRestriction_eq
    (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra]
    (H' : LieSubalgebra K (derivedSeries K S 1)) [H'.IsCartanSubalgebra]
    (hS : H.comap (derivedSeriesProj K L) ≤ S)
    (hH' : H'.comap (derivedSeriesProj K S) = (H.comap (derivedSeriesProj K L)).comap S.incl)
    (p : L →ₗ[K] S) (hp : ∀ x : S, p x = x) (hpl : ∀ (s : S) (x : L), p ⁅(s : L), x⁆ = ⁅s, p x⁆) :
    ∃ θ : 𝒮 (center K L) ⊗[K] 𝒮 H →ₐ[K] 𝒮 (center K S) ⊗[K] 𝒮 H',
      Function.Surjective θ ∧ θ.comp (reductiveCartanRestriction H) =
        (reductiveCartanRestriction H').comp (_root_.SymmetricAlgebra.map K p) := by
  let j : center K L × H →ₗ[K] L := (center K L).toSubmodule.subtype.coprod
    ((derivedSeries K L 1).toSubmodule.subtype ∘ₗ H.incl.toLinearMap)
  let ρ := (reductiveCartanRestriction H').comp (_root_.SymmetricAlgebra.map K p)
  let θ := (ρ.comp (_root_.SymmetricAlgebra.map K j)).comp
    (_root_.SymmetricAlgebra.prodEquiv K (center K L) H).symm.toAlgHom
  have hθ (z : center K L) (c : H) : θ (ιₛ _ z ⊗ₜ 1 + 1 ⊗ₜ ιₛ _ c) =
      ρ (ιₛ L ((z : L) + ((c : derivedSeries K L 1) : L))) := by
    rw [← _root_.SymmetricAlgebra.prodEquiv_ι (R := K) (M := center K L) (N := H) (z, c)]
    exact congrArg ρ ((congrArg _ (AlgEquiv.symm_apply_apply _ _)).trans (by simp [j]))
  have hcomp : θ.comp (reductiveCartanRestriction H) = ρ := by
    refine _root_.SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)
    let c := killingCartanProjection H (derivedSeriesProj K L x)
    have hd : killingCartanProjection H (derivedSeriesProj K L x - c) = 0 := by
      rw [map_sub, killingCartanProjection_coe, sub_self]
    have hx : x = ((centerDerivedEquiv K L x).1 + ((c : derivedSeries K L 1) : L)) +
        ((derivedSeriesProj K L x - c : derivedSeries K L 1) : L) := by
      conv_lhs => rw [← centerDerivedEquiv_fst_add_derivedSeriesProj K L x]
      rw [LieSubmodule.coe_sub]
      abel
    have h : ρ (ιₛ L x) = ρ (ιₛ L ((centerDerivedEquiv K L x).1 +
        ((c : derivedSeries K L 1) : L))) := by
      conv_lhs => rw [hx, map_add, map_add]
      rw [add_eq_left, AlgHom.comp_apply, _root_.SymmetricAlgebra.map_apply_ι]
      exact reductiveCartanRestriction_ι_proj_eq_zero hS hH' hpl hd
    have h' := reductiveCartanRestriction_ι H x
    rw [← derivedSeriesProj_apply] at h'
    exact ((congrArg θ h').trans (hθ _ _)).trans h.symm
  refine ⟨θ, Function.Surjective.of_comp (g := reductiveCartanRestriction H) ?_, hcomp⟩
  rw [← AlgHom.coe_comp, hcomp, AlgHom.coe_comp]
  exact (reductiveCartanRestriction_surjective H').comp
    (SymmetricAlgebra.map_surjective K p fun s ↦ ⟨(s : L), hp s⟩)

end Cartan

/-! ### The Harish-Chandra homomorphism of a graded Lie algebra -/

section Graded

variable {ℒ : ℤ → Submodule K L} [GradedLieAlgebra ℒ] {h : L}
  (hh : ∀ n : ℤ, ∀ x ∈ ℒ n, ⁅h, x⁆ = (n : K) • x)

include hh

omit [FiniteDimensional K L] [HasCentralRadical K L] [CharZero K] in
/-- A grading element acts semisimply. -/
theorem isSemisimple_ad_of_forall_lie_eq_smul : (ad K L h).IsSemisimple := by
  refine isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.2 ?_)
  rw [← (DirectSum.Decomposition.isInternal ℒ).submodule_iSup_eq_top]
  exact iSup_le fun n ↦ le_iSup_of_le (n : K) fun x hx ↦
    Module.End.mem_eigenspace_iff.2 (hh n x hx)

/-- The Levi subalgebra of a graded reductive Lie algebra with a grading element is reductive. -/
theorem hasCentralRadical_gradedLevi : HasCentralRadical K (gradedLevi ℒ) :=
  hasCentralRadical_of_forall_mem_iff_lie_eq_zero (isSemisimple_ad_of_forall_lie_eq_smul hh) _
    fun _ ↦ mem_gradedLevi_iff_lie_eq_zero hh

/-- **The relative Harish-Chandra homomorphism is finite.** Let `𝔤` be a finite-dimensional
reductive Lie algebra over an algebraically closed field of characteristic zero, graded by `ℤ`
through the eigenvalues of a grading element, with Levi subalgebra `𝔪` of degree zero. Then
`Z(U(𝔪))` is a finite module over `Z(U(𝔤))` through `TauCeti.gradedCenterHom`. -/
theorem finite_gradedCenterHom [IsAlgClosed K] : (gradedCenterHom ℒ).Finite := by
  have := hasCentralRadical_gradedLevi hh
  have hAB := isCompl_gradedNilradical_gradedOppositeParabolic ℒ
  rw [gradedCenterHom_def]
  refine UniversalEnvelopingAlgebra.finite_parabolicCenterHom _ _ _ ?_
  let p := UniversalEnvelopingAlgebra.parabolicSymbolMap hAB (gradedLeviProj ℒ)
  let σ := UniversalEnvelopingAlgebra.parabolicInvariantsHom hAB (gradedLeviProj ℒ)
    (exists_gradedLeviProj_eq ℒ)
  -- the Cartan subalgebra `z(𝔤) ⊕ H` of `𝔤` contains `h`, so it is a Cartan subalgebra of `𝔪`
  obtain ⟨H, _, hH⟩ := exists_isCartanSubalgebra_mem_of_isSemisimple_ad
    (isSemisimple_ad_derivedSeriesProj K L (isSemisimple_ad_of_forall_lie_eq_smul hh))
  have hS : H.comap (derivedSeriesProj K L) ≤ gradedLevi ℒ := fun x hx ↦
    (mem_gradedLevi_iff_lie_eq_zero hh).2 (LieSubalgebra.lie_eq_zero_of_mem
      (H := H.comap (derivedSeriesProj K L)) hH hx)
  have := LieSubalgebra.isCartanSubalgebra_comap_incl hS
  obtain ⟨θ, hθ, hcomp⟩ := exists_algHom_comp_reductiveCartanRestriction_eq H
    (((H.comap (derivedSeriesProj K L)).comap (gradedLevi ℒ).incl).map (derivedSeriesProj K _))
    hS (comap_map_derivedSeriesProj _) p
      (parabolicSymbolMap_gradedLeviProj_coe ℒ) (parabolicSymbolMap_gradedLeviProj_lie ℒ)
  let H' := ((H.comap (derivedSeriesProj K L)).comap (gradedLevi ℒ).incl).map
    (derivedSeriesProj K (gradedLevi ℒ))
  let f := (reductiveCartanRestriction H').comp
    (SymmetricAlgebra.lieInvariants K (gradedLevi ℒ) (gradedLevi ℒ)).val
  have hfσ : f.comp σ = (θ.comp (reductiveCartanRestriction H)).comp
      (SymmetricAlgebra.lieInvariants K L L).val := by
    rw [hcomp]
    exact AlgHom.ext fun x ↦ congrArg (reductiveCartanRestriction H')
      (UniversalEnvelopingAlgebra.coe_parabolicInvariantsHom_apply hAB _ _ x)
  have hfin : (f.comp σ).Finite := by
    rw [hfσ, AlgHom.comp_assoc]
    exact (AlgHom.Finite.of_surjective θ hθ).comp
      H.finite_reductiveCartanRestriction_comp_val
  -- `S(𝔪)^𝔪` embeds into a finite module over the noetherian ring `S(𝔤)^𝔤`
  have := SymmetricAlgebra.isNoetherianRing_lieInvariants K L
  exact AlgHom.Finite.of_comp_finite_of_injective
    H'.injective_reductiveCartanRestriction_comp_val hfin

open _root_.TauCeti.UniversalEnvelopingAlgebra in
/-- **Finiteness under the centre passes to the Levi subalgebra.** Let `r : V → W` be a linear map
from a `𝔤`-module to an `𝔪`-module which intertwines the actions of `𝔪` and kills `𝔫 V`. If `v` is
finite under `Z(U(𝔤))`, then `r v` is finite under `Z(U(𝔪))`. -/
theorem isCenterFinite_gradedLevi [IsAlgClosed K] {V W : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [AddCommGroup W] [Module K W]
    [LieRingModule (gradedLevi ℒ) W] [LieModule K (gradedLevi ℒ) W] {r : V →ₗ[K] W}
    (hr : ∀ x ∈ gradedNilradical ℒ, ∀ v, r ⁅x, v⁆ = 0)
    (hr' : ∀ (m : gradedLevi ℒ) (v : V), r ⁅(m : L), v⁆ = ⁅m, r v⁆) {v : V}
    (hv : IsCenterFinite K L v) : IsCenterFinite K (gradedLevi ℒ) (r v) :=
  hv.map_of_finite (finite_gradedCenterHom hh) r fun z ↦
    map_centralAction_eq_gradedCenterHom hh hr hr' z v

end Graded

end TauCeti
