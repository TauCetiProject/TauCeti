/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.PoincareDuality
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Morse cochains with values in `L^∨` and the dual of the Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f` with orientation data `𝔬` for its unstable manifolds, and `L` a
local coefficient system of modules over a commutative ring `R` on `M`. Two cochain models of
Morse cohomology with coefficients built from `L` are on record:

* the **dual complex** `Hom_R(C_*(f; L), R)` (`CochainComplex.linearDual` of
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplex`), whose term of degree `i` is
  the module of linear forms on the Morse chains of index `i` with coefficients in `L`, and whose
  differential is `α ↦ (-1) ^ (i + 1) α ∘ ∂`;
* the **direct cochains** with values in the dual system `L^∨`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex` of
  `TauCeti.LocalCoefficientSystem.dual`), whose term of degree `i` is the module of families `a`
  with `a q ∈ L(q)^∨`, supported on the critical points of index `i`, and whose differential is the
  coboundary built from the transports of `L^∨` along the reversed trajectories.

This file identifies the two. The construction is purely about transposition, and needs no
finiteness, projectivity or reflexivity of the fibres of `L`. It rests on the transposition facts of
`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Cochain`: for the pairing
`⟨a, x⟩ = ∑_q a q (x q)` of a cochain `a` with values in `L^∨` with a chain `x` with coefficients in
`L` (`TauCeti.twistedMorseDualPairing`), the coboundary is adjoint to the boundary,
`⟨δ a, x⟩ = ⟨a, ∂ x⟩` (`twistedMorseDualPairing_twistedMorseCoboundary`), so `δ² = 0`
with values in `L^∨`, in all universes
(`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual`).

* **Forms as cochains.** A form `α` on the chains of index `i` gives the cochain whose value at a
  critical point `q` is the restriction of `α` to the fibre `L(q)`
  (`IsMorseSmale.twistedMorseDualRestriction`), multiplied by the sign
  `(-1) ^ ((ind q + 1).choose 2)` (`IsMorseSmale.twistedMorseDualToCochain`). It is supported on
  the critical points of index `i`, every such cochain arises from exactly one form, and the sign
  absorbs the sign `(-1) ^ (i + 1)` of the dual differential: the coboundary of the cochain of `α`
  is the cochain of `(-1) ^ (i + 1) α ∘ ∂`
  (`IsMorseSmale.twistedMorseCoboundary_twistedMorseDualToCochain`).
* **The isomorphism of complexes.** So the dual of the Morse complex with coefficients in `L` is
  isomorphic to the Morse cochain complex with values in `L^∨`
  (`IsMorseSmale.twistedMorseComplexLinearDualIso`), and their cohomologies agree. Here the
  coefficient ring lives in the maximum of the universes of `M` and the fibres of `L`, since
  the dual complex is formed among modules in the universe of the chains.
* **Compatibility with Poincaré duality.** Both complexes are identified with the Morse complex of
  `-f`, with coefficients in a local system `N` whose fibres at the critical points are identified
  with the dual fibres of `L`: the dual complex by
  `TauCeti.IsAdaptedPseudoGradient.twistedMorseLinearDualHom`, the direct cochains by
  `TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainNegHom`. The sign of the cochain of a form
  cancels the sign of the second identification, so the isomorphism of complexes intertwines them
  (`IsMorseSmale.twistedMorseComplexLinearDualIso_hom_f_comp_twistedMorseCochainNegHom`). Hence
  the two Poincaré duality isomorphisms
  `TauCeti.IsAdaptedPseudoGradient.twistedMorseCohomologyEquivNegHomology` and
  `TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainCohomologyEquivNegHomology` agree under the
  identification of cohomology
  (`IsMorseSmale.twistedMorseCohomologyEquivNegHomology_eq_trans`).

The direct cochains with values in `L` itself are not covered here: identifying them with the dual
of the Morse complex with coefficients in `L^∨` needs `L` to be identified with `L^∨∨`, which holds
exactly when the fibres of `L` at the critical points are reflexive
(`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.DoubleDual`).

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `twistedMorseDualToCochain`: a form on the chains of index `i` read as a cochain with values in
  `L^∨`.
* `twistedMorseCoboundary_twistedMorseDualToCochain`: it carries the dual differential to the
  coboundary.
* `twistedMorseComplexLinearDualIso`: the dual of the Morse complex with coefficients in `L` is the
  Morse cochain complex with values in `L^∨`.
* `twistedMorseComplexLinearDualIso_hom_f_comp_twistedMorseCochainNegHom` and
  `twistedMorseCohomologyEquivNegHomology_eq_trans`: compatibility with Poincaré duality.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (cohomology with local
  coefficients).
-/

public section

open CategoryTheory Limits Set Module
open scoped ContDiff Manifold

universe u w uE uM w'

namespace TauCeti

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

/-! ### Forms on the Morse chains as cochains with values in `L^∨` -/

section Comparison

variable {R : Type u} [CommRing R] {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {L : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M)}

/-- The coboundary of the restrictions of a form `α` on the chains of index `i` is the family of
restrictions of `α ∘ ∂`, a form on the chains of index `i + 1`. -/
private theorem twistedMorseCoboundary_twistedMorseDualRestriction (i : ℤ)
    (α : Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) :
    hX.twistedMorseCoboundary 𝔬 L.dual hf (h.twistedMorseDualRestriction hf 𝔬 L i α) =
      h.twistedMorseDualRestriction hf 𝔬 L (i + 1)
        (α ∘ₗ ((h.twistedMorseComplex hf 𝔬 L).d (-(i + 1)) (-i)).hom) := by
  refine twistedMorseDualPairing_ext fun x ↦ ?_
  refine (twistedMorseDualPairing_twistedMorseCoboundary (hX := hX) 𝔬 hf _ x).trans ?_
  rw [h.twistedMorseDualPairing_twistedMorseDualRestriction,
    h.twistedMorseDualPairing_twistedMorseDualRestriction, LinearMap.comp_apply,
    h.twistedMorseComplex_d_twistedMorseComplexOfChains (by ring)]

variable (L) in
/-- **A form on the Morse chains of index `i` read as a cochain with values in `L^∨`.** The value at
a critical point `q` of the cochain of a form `α` on the term of degree `-i` of the Morse complex of
`f` with coefficients in `L`, the chains supported on the critical points of index `i`, is the
restriction `v ↦ α v` of `α` to the fibre of `L` at `q`
(`IsMorseSmale.twistedMorseDualRestriction`), multiplied by the sign
`(-1) ^ ((ind q + 1).choose 2)`. It vanishes unless `q` has index `i`. -/
noncomputable def twistedMorseDualToCochain (i : ℤ) :
    Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i)) →ₗ[R]
      ((q : criticalPoints 𝓘(ℝ, E) f) → Dual R (L.obj (FundamentalGroupoid.mk (q : M)))) :=
  LinearMap.pi fun q ↦ ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) •
    (LinearMap.proj q ∘ₗ h.twistedMorseDualRestriction hf 𝔬 L i)

/-- The cochain of a form is the family of its restrictions with the signs
`(-1) ^ ((ind q + 1).choose 2)`. -/
private theorem twistedMorseDualToCochain_apply_eq (i : ℤ)
    (α : Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) (q : criticalPoints 𝓘(ℝ, E) f) :
    h.twistedMorseDualToCochain hf 𝔬 L i α q =
      ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) •
        h.twistedMorseDualRestriction hf 𝔬 L i α q :=
  rfl

/-- The value at `q` of the cochain of a form `α` on the chains of index `i`, evaluated at an
element `v` of the fibre of `L` at `q`, is `α` evaluated at `v` read as a chain supported at `q`,
multiplied by the sign `(-1) ^ ((ind q + 1).choose 2)`. -/
@[simp]
theorem twistedMorseDualToCochain_apply_apply [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (i : ℤ)
    (α : Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) (q : criticalPoints 𝓘(ℝ, E) f)
    (v : L.obj (FundamentalGroupoid.mk (q : M))) :
    h.twistedMorseDualToCochain hf 𝔬 L i α q v =
      ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) •
        α (h.twistedMorseComplexOfChains hf 𝔬 L (-i) (Pi.single q v)) := by
  rw [twistedMorseDualToCochain_apply_eq, LinearMap.smul_apply,
    twistedMorseDualRestriction_apply_apply]

/-- The cochain of a form on the chains of index `i` vanishes at every critical point whose index
is not `i`. -/
theorem twistedMorseDualToCochain_apply_eq_zero {i : ℤ}
    (α : Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) ≠ i) :
    h.twistedMorseDualToCochain hf 𝔬 L i α q = 0 := by
  rw [twistedMorseDualToCochain_apply_eq, twistedMorseDualRestriction_apply_eq_zero α hq,
    smul_zero]

/-- **The cochain of a form on the chains of index `i` has degree `i`.** -/
theorem twistedMorseDualToCochain_mem (i : ℤ)
    (α : Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) :
    h.twistedMorseDualToCochain hf 𝔬 L i α ∈ twistedMorseCochainGrading f L.dual i :=
  mem_twistedMorseCochainGrading_iff.2 fun _ hq ↦
    h.twistedMorseDualToCochain_apply_eq_zero hf 𝔬 α hq

/-- Reading forms on the chains of index `i` as cochains with values in `L^∨` is injective. -/
theorem twistedMorseDualToCochain_injective (i : ℤ) :
    Function.Injective (h.twistedMorseDualToCochain hf 𝔬 L i) := by
  intro α β hαβ
  -- The signs are involutions, so the families of restrictions agree.
  refine h.twistedMorseDualRestriction_injective i (funext fun q ↦ ?_)
  have := congrArg (((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) • ·)
    (congrFun hαβ q)
  simpa only [twistedMorseDualToCochain_apply_eq, neg_one_pow_smul_neg_one_pow_smul] using this

/-- **Every cochain of degree `i` with values in `L^∨` comes from a form on the chains of index
`i`.** -/
theorem exists_twistedMorseDualToCochain_eq {i : ℤ}
    {a : (q : criticalPoints 𝓘(ℝ, E) f) → Dual R (L.obj (FundamentalGroupoid.mk (q : M)))}
    (ha : a ∈ twistedMorseCochainGrading f L.dual i) :
    ∃ α, h.twistedMorseDualToCochain hf 𝔬 L i α = a := by
  -- Up to the signs `(-1) ^ ((ind q + 1).choose 2)`, which are involutions, `a` is the family of
  -- restrictions of a form.
  have hb : (fun q ↦ ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) • a q :
      (q : criticalPoints 𝓘(ℝ, E) f) → Dual R (L.obj (FundamentalGroupoid.mk (q : M)))) ∈
      twistedMorseCochainGrading f L.dual i :=
    mem_twistedMorseCochainGrading_iff.2 fun q hq ↦
      (congrArg _ (mem_twistedMorseCochainGrading_iff.1 ha q hq)).trans (smul_zero _)
  obtain ⟨α, hα⟩ := h.exists_twistedMorseDualRestriction_eq hb
  exact ⟨α, funext fun q ↦ by
    simp only [twistedMorseDualToCochain_apply_eq, hα, neg_one_pow_smul_neg_one_pow_smul]⟩

variable (hX) in
/-- The coboundary with values in `L^∨`, read on families of dual forms. -/
private noncomputable def dualCoboundary
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → Dual R (L.obj (FundamentalGroupoid.mk (q : M)))) :
    (q : criticalPoints 𝓘(ℝ, E) f) → Dual R (L.obj (FundamentalGroupoid.mk (q : M))) :=
  hX.twistedMorseCoboundary 𝔬 L.dual hf a

/-- **The cochain of a form carries the dual differential to the coboundary.** For a form `α` on
the chains of index `i`, the coboundary with values in `L^∨` of the cochain of `α` is the cochain of
the form `(-1) ^ (i + 1) α ∘ ∂` on the chains of index `i + 1`, the differential of `α` in the dual
`Hom_R(C_*(f; L), R)` of the Morse complex. -/
theorem twistedMorseCoboundary_twistedMorseDualToCochain (i : ℤ)
    (α : Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) :
    hX.twistedMorseCoboundary 𝔬 L.dual hf (h.twistedMorseDualToCochain hf 𝔬 L i α) =
      h.twistedMorseDualToCochain hf 𝔬 L (i + 1)
        ((i + 1).negOnePow • α ∘ₗ ((h.twistedMorseComplex hf 𝔬 L).d (-(i + 1)) (-i)).hom) := by
  set β := α ∘ₗ ((h.twistedMorseComplex hf 𝔬 L).d (-(i + 1)) (-i)).hom
  -- The cochains with values in `L^∨` are families of dual forms only up to unfolding
  -- `LocalCoefficientSystem.dual`; the identity is proved for `dualCoboundary`, which reads the
  -- coboundary on families of dual forms, and is the coboundary by definition.
  suffices key : dualCoboundary hX hf 𝔬 (h.twistedMorseDualToCochain hf 𝔬 L i α) =
      h.twistedMorseDualToCochain hf 𝔬 L (i + 1) ((i + 1).negOnePow • β) from key
  funext p
  -- The sign `(-1) ^ ((ind + 1).choose 2)` against the coboundary: up to the sign `(-1) ^ ind p`,
  -- the coboundary of the cochain of `α` is `(-1) ^ ((ind p + 1).choose 2)` times the coboundary
  -- of the restrictions of `α`, which are the restrictions of `β = α ∘ ∂`.
  have hs : ((-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p) •
      dualCoboundary hX hf 𝔬 (h.twistedMorseDualToCochain hf 𝔬 L i α) p =
      ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p + 1).choose 2) •
        h.twistedMorseDualRestriction hf 𝔬 L (i + 1) β p :=
    (twistedMorseCoboundary_neg_one_pow_choose_smul (hX := hX) (𝔬 := 𝔬) (L := L.dual) hf
      (h.twistedMorseDualRestriction hf 𝔬 L i α) p).trans
      (congrArg _ (congrFun (h.twistedMorseCoboundary_twistedMorseDualRestriction hf 𝔬 i α) p))
  rw [twistedMorseDualToCochain_apply_eq, Units.smul_def, map_zsmul, Pi.smul_apply,
    ← neg_one_pow_smul_neg_one_pow_smul (R := ℤ) (manifoldMorseIndex 𝓘(ℝ, E) f p)
      (dualCoboundary hX hf 𝔬 (h.twistedMorseDualToCochain hf 𝔬 L i α) p), hs]
  by_cases hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = i + 1
  · -- In degree `i + 1` the sign of the dual differential is `(-1) ^ ind p`.
    have hsign : (((i + 1).negOnePow : ℤˣ) : ℤ) = (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p := by
      rw [← hp, Int.coe_negOnePow_natCast]
    rw [hsign, smul_comm]
  · -- Off degree `i + 1` both sides vanish.
    simp [twistedMorseDualRestriction_apply_eq_zero β hp]

end Comparison

/-! ### The isomorphism of complexes -/

section Complex

variable {R : Type (max uM w)} [CommRing R] {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  (L : LocalCoefficientSystem.{max uM w, uM, w} R (TopCat.of M))

/-- Forms on the chains of index `i`, the term of degree `i` of the dual complex, are the cochains
of degree `i` with values in `L^∨`. -/
private noncomputable def linearDualXEquiv (i : ℤ) :
    (CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L)).X i ≃ₗ[R]
      (hX.twistedMorseCochainComplex 𝔬 L.dual hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf)).X i :=
  (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)).trans <|
    (LinearEquiv.ofBijective ((h.twistedMorseDualToCochain hf 𝔬 L i).codRestrict
        (twistedMorseCochainGrading f L.dual i) (h.twistedMorseDualToCochain_mem hf 𝔬 i))
      ⟨fun _ _ hαβ ↦ h.twistedMorseDualToCochain_injective hf 𝔬 i (congrArg Subtype.val hαβ),
        fun a ↦ (h.exists_twistedMorseDualToCochain_eq hf 𝔬 a.property).imp fun _ hα ↦
          Subtype.ext hα⟩).trans
      (twistedMorseCochainComplexXEquiv hf _ i).symm

private theorem twistedMorseCochainComplexXEquiv_linearDualXEquiv (i : ℤ)
    (α : (CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L)).X i) :
    (twistedMorseCochainComplexXEquiv hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) i
        (h.linearDualXEquiv hf 𝔬 L i α) :
        (q : criticalPoints 𝓘(ℝ, E) f) → L.dual.obj (FundamentalGroupoid.mk (q : M))) =
      h.twistedMorseDualToCochain hf 𝔬 L i
        (CochainComplex.linearDualXEquiv _ (neg_add_cancel i) α) := by
  simp only [linearDualXEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  -- The value of `LinearEquiv.ofBijective` of the corestriction is the cochain of the form.
  rfl

/-- **The dual of the Morse complex with coefficients in `L` is the Morse cochain complex with
values in `L^∨`.** Under the Morse–Smale condition, the dual `Hom_R(C_*(f; L), R)` of the Morse
complex of `f` with coefficients in a local system `L` is isomorphic to the Morse cochain complex of
`f` with values in the dual local system `L^∨`. In degree `i` it sends a form `α` on the chains of
index `i` to the family of its restrictions to the fibres of `L` at the critical points of index
`i`, with the signs `(-1) ^ ((i + 1).choose 2)`
(`IsMorseSmale.twistedMorseCochainComplexXEquiv_twistedMorseComplexLinearDualIso_hom_f`). No
finiteness, projectivity or reflexivity of the fibres of `L` is needed. -/
noncomputable def twistedMorseComplexLinearDualIso :
    CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L) ≅
      hX.twistedMorseCochainComplex 𝔬 L.dual hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ (h.linearDualXEquiv hf 𝔬 L i).toModuleIso) <| by
    rintro i _ rfl
    -- Read as families, both composites send a form `α` of degree `i` to the cochain of the form
    -- `(-1) ^ (i + 1) α ∘ ∂` of degree `i + 1`.
    have key (α : (CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L)).X i) :
        (twistedMorseCochainComplexXEquiv hf _ (i + 1)
          (((hX.twistedMorseCochainComplex 𝔬 L.dual hf
            (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf)).d i (i + 1)).hom
              (h.linearDualXEquiv hf 𝔬 L i α)) :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.dual.obj (FundamentalGroupoid.mk (q : M))) =
        twistedMorseCochainComplexXEquiv hf _ (i + 1) (h.linearDualXEquiv hf 𝔬 L (i + 1)
          (((CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L)).d i (i + 1)).hom α)) := by
      rw [twistedMorseCochainComplexXEquiv_d_of_add_one_eq hf _ rfl,
        h.twistedMorseCochainComplexXEquiv_linearDualXEquiv,
        h.twistedMorseCochainComplexXEquiv_linearDualXEquiv,
        h.twistedMorseCoboundary_twistedMorseDualToCochain]
      congr 1
      ext x
      rw [CochainComplex.linearDualXEquiv_d_apply (neg_add_cancel i) (neg_add_cancel (i + 1)),
        LinearMap.smul_apply, LinearMap.comp_apply]
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦
      (twistedMorseCochainComplexXEquiv hf _ (i + 1)).injective (Subtype.ext ?_))
    -- The goal is `key α` by definition: the components of `isoOfComponents` are the
    -- `LinearEquiv.toModuleIso` of `linearDualXEquiv`, and the value of a composite of morphisms
    -- of modules is the composite of their values.
    exact key α

/-- In degree `i`, the isomorphism `twistedMorseComplexLinearDualIso` sends a form `α` on the chains
of index `i` to its cochain `IsMorseSmale.twistedMorseDualToCochain`. -/
@[simp]
theorem twistedMorseCochainComplexXEquiv_twistedMorseComplexLinearDualIso_hom_f (i : ℤ)
    (α : (CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L)).X i) :
    -- The term of degree `i` of the dual complex is written as the module of cochains, its simp
    -- normal form (`CochainComplex.linearHomComplex_X`), so that this is a valid simp lemma.
    (twistedMorseCochainComplexXEquiv hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) i
        ((ModuleCat.Hom.hom (A := ModuleCat.of R (CochainComplex.HomComplex.Cochain
          (h.twistedMorseComplex hf 𝔬 L)
          ((CochainComplex.singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)) i))
          ((h.twistedMorseComplexLinearDualIso hf 𝔬 L).hom.f i)) α)).val =
      h.twistedMorseDualToCochain hf 𝔬 L i
        (CochainComplex.linearDualXEquiv _ (neg_add_cancel i) α) :=
  -- The component of `isoOfComponents` in degree `i` is `linearDualXEquiv` by definition.
  h.twistedMorseCochainComplexXEquiv_linearDualXEquiv hf 𝔬 L i α

/-- In degree `i`, the inverse of the isomorphism `twistedMorseComplexLinearDualIso` sends a cochain
`a` of degree `i` with values in `L^∨` to the form on the chains of index `i` whose cochain
`IsMorseSmale.twistedMorseDualToCochain` is `a`. -/
@[simp]
theorem twistedMorseDualToCochain_twistedMorseComplexLinearDualIso_inv_f (i : ℤ)
    (a : (hX.twistedMorseCochainComplex 𝔬 L.dual hf
      (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf)).X i) :
    -- The term of degree `i` of the dual complex is written in simp normal form, as in
    -- `twistedMorseCochainComplexXEquiv_twistedMorseComplexLinearDualIso_hom_f`.
    h.twistedMorseDualToCochain hf 𝔬 L i (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)
        ((ModuleCat.Hom.hom (B := ModuleCat.of R (CochainComplex.HomComplex.Cochain
          (h.twistedMorseComplex hf 𝔬 L)
          ((CochainComplex.singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)) i))
          ((h.twistedMorseComplexLinearDualIso hf 𝔬 L).inv.f i)) a)) =
      (twistedMorseCochainComplexXEquiv hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) i a).val := by
  rw [← twistedMorseCochainComplexXEquiv_twistedMorseComplexLinearDualIso_hom_f]
  have hi : (h.twistedMorseComplexLinearDualIso hf 𝔬 L).inv.f i ≫
      (h.twistedMorseComplexLinearDualIso hf 𝔬 L).hom.f i = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hi, ModuleCat.hom_id, LinearMap.id_apply]

end Complex

end IsMorseSmale

/-! ### Compatibility with Poincaré duality -/

section Transpose

variable {S : Type u} [CommRing S] {hX : IsAdaptedPseudoGradient f X}
  (hf : IsMorse 𝓘(ℝ, E) f) {𝔬 : MorseOrientation f X} {𝔬' : MorseOrientation (-f) (-X)}
  {L : LocalCoefficientSystem.{u, uM, w} S (TopCat.of M)}
  {N : LocalCoefficientSystem.{u, uM, w'} S (TopCat.of M)}
  (e : ∀ q : criticalPoints 𝓘(ℝ, E) (-f),
    N.obj (FundamentalGroupoid.mk (q : M)) ≃ₗ[S] Dual S (L.obj (FundamentalGroupoid.mk (q : M))))

/-- **A transposed boundary of `-f` is a coboundary with values in `L^∨`.** If, under
identifications `e` of the fibres of `N` at the critical points with the dual fibres of `L`, the
boundary of `-f` with coefficients in `N` is the transpose of the boundary of `f` with coefficients
in `L` up to the sign `(-1) ^ ind_f p` (the hypothesis of
`TauCeti.IsAdaptedPseudoGradient.twistedMorseCohomologyEquivNegHomology`), then under the same
identifications it is the coboundary of `f` with values in `L^∨` up to the same sign (the hypothesis
of `TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainCohomologyEquivNegHomology`). -/
theorem apply_twistedMorseBoundary_neg_eq_twistedMorseCoboundaryMap_dual
    (htr : ∀ c p, e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)).dualMap (e q (c q)))
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, hX.twistedMorseCoboundaryMap 𝔬 L.dual (Set.equivOfEq criticalPoints_neg q)
          (Set.equivOfEq criticalPoints_neg p) (e q (c q)) :=
  (htr c p).trans (congrArg _ (finsum_congr fun _ ↦
    (LinearMap.congr_fun (twistedMorseCoboundaryMap_dual (hX := hX) 𝔬 L _ _) _).symm))

end Transpose

namespace IsMorseSmale

section PoincareDuality

variable {S : Type (max uM w)} [CommRing S] {hX : IsAdaptedPseudoGradient f X}
  (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {𝔬 : MorseOrientation f X}
  {𝔬' : MorseOrientation (-f) (-X)}
  {L : LocalCoefficientSystem.{max uM w, uM, w} S (TopCat.of M)}
  {N : LocalCoefficientSystem.{max uM w, uM, max uM w} S (TopCat.of M)}
  -- The local system `N` on `M`, with fibres at the critical points identified with the dual fibres
  -- of `L` by `e`.
  (e : ∀ q : criticalPoints 𝓘(ℝ, E) (-f),
    N.obj (FundamentalGroupoid.mk (q : M)) ≃ₗ[S] Dual S (L.obj (FundamentalGroupoid.mk (q : M))))

/-- **The isomorphism of complexes is compatible with the identifications with `-f`.** Reading a
form on the chains of `f` of index `i` as a chain of `-f` with coefficients in `N`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseLinearDualHom`) is the same as reading it first as a
cochain with values in `L^∨` (`IsMorseSmale.twistedMorseComplexLinearDualIso`), then as a chain of
`-f` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainNegHom`): the two signs
`(-1) ^ ((ind q + 1).choose 2)` cancel. -/
theorem twistedMorseComplexLinearDualIso_hom_f_comp_twistedMorseCochainNegHom (i j : ℤ) :
    (hMS.twistedMorseComplexLinearDualIso hf 𝔬 L).hom.f i ≫
        twistedMorseCochainNegHom (L := L.dual) 𝔬' hf e
          (hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) hMS i j =
      twistedMorseLinearDualHom.{uE, uM, w, uM} 𝔬 hf 𝔬' e hMS i j := by
  classical
  by_cases hij : i + -(Module.finrank ℝ E : ℤ) = j
  · refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ((hMS.neg hf).twistedMorseComplexXEquiv hf.neg
      𝔬' N j).injective (Subtype.ext (funext fun q ↦ (e q).injective (LinearMap.ext fun v ↦ ?_))))
    rw [ModuleCat.hom_comp, LinearMap.comp_apply,
      twistedMorseComplexXEquiv_twistedMorseCochainNegHom (L := L.dual) (𝔬' := 𝔬') hf e
        (hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) hMS hij,
      twistedMorseComplexXEquiv_twistedMorseLinearDualHom.{uE, uM, w, uM} hf e hMS hij,
      apply_twistedMorseDualToNegChain_apply]
    -- The fibres of `N` are identified with those of `L^∨` by the same `e`, read as dual forms.
    refine (LinearMap.congr_fun
      (apply_twistedMorseCochainToNegChainEquiv_apply (L := L.dual) e _ q) v).trans ?_
    rw [hMS.twistedMorseCochainComplexXEquiv_twistedMorseComplexLinearDualIso_hom_f]
    refine (LinearMap.smul_apply (M := L.obj (FundamentalGroupoid.mk (q : M))) (M₂ := S)
      ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) _ v).trans ?_
    -- The signs at `q` and at `q` read as a critical point of `f` agree, and cancel.
    exact (congrArg _ (hMS.twistedMorseDualToCochain_apply_apply hf 𝔬 i _
      (Set.equivOfEq criticalPoints_neg q) v)).trans (neg_one_pow_smul_neg_one_pow_smul _ _)
  · rw [twistedMorseCochainNegHom_eq_zero (L := L.dual) (𝔬' := 𝔬') hf e
        (hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) hMS hij,
      twistedMorseLinearDualHom_eq_zero.{uE, uM, w, uM} hf e hMS hij, Limits.comp_zero]

/-- **The two Poincaré dualities agree.** If, under identifications `e` of the fibres of `N` at the
critical points with the dual fibres of `L`, the boundary of `-f` with coefficients in `N` is the
signed transpose of the boundary of `f` with coefficients in `L`, then for `i + k = n` the Poincaré
duality of the dual complex `Hom_R(C_*(f; L), R)`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseCohomologyEquivNegHomology`) is the identification of
its cohomology with that of the Morse cochain complex with values in `L^∨`
(`IsMorseSmale.twistedMorseComplexLinearDualIso`), followed by the Poincaré duality of these
cochains (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainCohomologyEquivNegHomology`). -/
theorem twistedMorseCohomologyEquivNegHomology_eq_trans
    (htr : ∀ c p, e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)).dualMap (e q (c q)))
    {i k : ℤ} (hik : i + k = Module.finrank ℝ E) :
    twistedMorseCohomologyEquivNegHomology.{uE, uM, w, uM} hf e htr hMS hik =
      (HomologicalComplex.homologyMapIso (hMS.twistedMorseComplexLinearDualIso hf 𝔬 L)
          i).toLinearEquiv.trans
        (twistedMorseCochainCohomologyEquivNegHomology (L := L.dual) hf e
          (apply_twistedMorseBoundary_neg_eq_twistedMorseCoboundaryMap_dual hf e htr)
          (hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) hMS hik) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).homologyπ i)).1 inferInstance x
  -- The identification of cohomology sends the class of `y` to the class of its image.
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (hMS.twistedMorseComplexLinearDualIso hf 𝔬 L).hom i) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  rw [twistedMorseCohomologyEquivNegHomology_homologyπ, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom, hπ,
    twistedMorseCochainCohomologyEquivNegHomology_homologyπ (L := L.dual) (𝔬' := 𝔬') hf e
      (apply_twistedMorseBoundary_neg_eq_twistedMorseCoboundaryMap_dual hf e htr)
      (hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) hMS hik]
  -- The two cycles of `-f` agree: in the Morse complex of `-f` they are the images of `y` under the
  -- two identifications with `-f`, which agree by
  -- `twistedMorseComplexLinearDualIso_hom_f_comp_twistedMorseCochainNegHom`.
  congr 1
  refine (ModuleCat.mono_iff_injective (HomologicalComplex.iCycles _ (-k))).1 inferInstance ?_
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i,
    ← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i,
    ← twistedMorseComplexLinearDualIso_hom_f_comp_twistedMorseCochainNegHom hMS hf e,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (HomologicalComplex.cyclesMap _ i),
    HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply]

end PoincareDuality

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
