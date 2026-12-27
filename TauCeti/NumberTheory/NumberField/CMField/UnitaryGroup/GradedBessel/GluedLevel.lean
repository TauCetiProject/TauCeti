/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedLevel
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SplitSquarefree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.GluedLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic

/-!
# Congruence levels inside the stabiliser of a glued lattice

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E`, graded by `X ⊕ Unit`
(the block `X` and a last vector) and a string of length `m`, that spans the glued lattice for
`u`, `a`, `π` (`TauCeti.FramedHermitianSpace.SpansGluedLattice`): read in the grading, its finite
frame is the glued basis `TauCeti.gradedGluedBasis` times a matrix of `GL_n(Ô)`.

For such `V`, with `π` a split squarefree witness along a finite set `P` of finite places
(`TauCeti.IsSplitSquarefree`), let `h` be an integral finite point of the unitary group of
`X ⊕ Unit` whose last row is congruent to that of `1` modulo `π`. The finite part of
`σ(h) = x⁻¹ diag(h, 1) x` (`TauCeti.FramedHermitianSpace.besselLeviSection`) then lies in `K₀`,
and it is `≡ 1` at every family of finite places `wᵢ` with `wᵢ, conj wᵢ ∉ P` at which `h` is. In
the coordinates of the glued basis (`TauCeti.exists_gradedGluedBasis_mul_map_eq`), the image of
`h` is `diag(h, 1)` itself for an even string. For an odd string it is the identity outside the
block `X`, the middle string vector and the glued vector; there, up to sign, its entries are those
of `h`, the last row of `h` divided by `π` (in the row of the middle string vector) or multiplied
by `star π` (in the row of the glued vector), the last column divided by `star π`, and the last
diagonal entry minus `1` divided by `π * star π` (`TauCeti.oddGluedExtension`): integral by the
congruence of the last row, the congruence of the last column modulo `star π` that unitarity
gives, and coprimality.

## Main results

In the namespace `TauCeti.FramedHermitianSpace`:

* `SpansGluedLattice.exists_finitePart_besselLeviSection_eq`: the general form, for a unitary `H`
  over `Ô` and an integral `p = π` coprime to `star p`.
* `SpansGluedLattice.finitePart_besselLeviSection_mem_integralAdelicUnitaryGroup`: `σ(h)_f ∈ K₀`.
* `SpansGluedLattice.finitePart_besselLeviSection_mem_residueLevel`: `σ(h)_f ≡ 1` at the `wᵢ`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Propositions 1.4.1, 1.5.1 and 1.6.1 (gluing lattices along their discriminant forms).

The two results are the counterparts of `New.Grading.inclXFin_mem_stdLevel` and
`New.Grading.inclXFin_mem_levelOf` in `grh/src/New/UpperBound/Seesaw/GluedLevel.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The matrix computation is that of TauCetiProject/TauCeti#56081 and
TauCetiProject/TauCeti#56622 by dga471 (`TauCeti.exists_oddGluedBasis_mul_map_eq`).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  TauCeti.adelicUnitaryGroup
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace FramedHermitianSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} {V : FramedHermitianSpace E s}
  {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {N c : E}
  {Y : V.gram.Grading (X ⊕ Unit) m N c} {u : unitary 𝔸ᶠ[E]} {a π : 𝔸ᶠ[E]ˣ}

/-- **Integral points of the definite block act integrally on a glued lattice.** Let `V` span the
glued lattice for `u`, `a`, `π`, and let `p ∈ Ô` with `p = π` be coprime to `star p`. For a
unitary `H` over `Ô` whose last row is congruent to that of `1` modulo `p`, the finite part of
`σ(H) = x⁻¹ diag(H, 1) x` (`besselLeviSection`) is a matrix `B` of `GL_n(Ô)`, and `B` reduces to
`1` in every reduction of `Ô` where `p * star p` becomes a unit and `H` becomes `1`. -/
theorem SpansGluedLattice.exists_finitePart_besselLeviSection_eq
    (hV : V.SpansGluedLattice Y u a π) {p : integralAdeles (𝓞 E) E} (hp : (p : 𝔸ᶠ[E]) = π)
    (hcop : IsCoprime p (star p)) {H : GL (X ⊕ Unit) (integralAdeles (𝓞 E) E)}
    (hH : H ∈ unitarySubgroup _) (hrow : ∀ j, p ∣ (H.val - 1) (.inr ()) j) :
    ∃ B : GL ι (integralAdeles (𝓞 E) E),
      (finitePart E s (V.besselLeviSection Y (ofFinite E 1
          (integralAdelicUnitaryGroupEquiv E _ ⟨H, hH⟩))) : GL ι 𝔸ᶠ[E]) = integralGL E ι B ∧
      ∀ {S : Type*} [CommRing S] (g : integralAdeles (𝓞 E) E →+* S), IsUnit (g (p * star p)) →
        H.val.map g = 1 → B.val.map g = 1 := by
  obtain ⟨k, hk⟩ := spansGluedLattice_iff.1 hV
  set φ := (integralAdeles (𝓞 E) E).val.toRingHom
  obtain ⟨M, hM, hred⟩ := exists_gradedGluedBasis_mul_map_eq φ m u a π hp
    (by rw [← hp]; exact coe_star_integralAdeles p) hcop
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hH) hrow
  set e := Y.indexEquiv
  set g := finitePart E s (V.besselLeviSection Y (ofFinite E 1
    (integralAdelicUnitaryGroupEquiv E _ ⟨H, hH⟩)))
  set x := V.frame.2
  -- In the coordinates of the grading, `x g x⁻¹` is `diag(H, 1)`.
  have hD : (GeneralLinearGroup.reindex _ e (x * (g : GL ι 𝔸ᶠ[E]) * x⁻¹)).val =
      fromBlocks (H.val.map φ) 0 0 1 := by
    have := congrArg (fun y ↦ y.val.val) (V.finiteGradedCoords_besselLeviSection Y
      (ofFinite E 1 (integralAdelicUnitaryGroupEquiv E _ ⟨H, hH⟩)))
    simp only [coe_finiteGradedCoords, coe_gradedInclusion, coe_unitaryEquivOfEq,
      finitePart_ofFinite, coe_integralAdelicUnitaryGroupEquiv, coe_integralGL] at this
    simpa [GeneralLinearGroup.reindex_apply, coe_finitePart, g, x, e, φ] using this
  -- With `G` the glued basis: `x = G k` and `G M = diag(H, 1) G`, so `g = k⁻¹ M k`.
  set G := (isUnit_gradedGluedBasis (X := X) (s := m) u a π).unit
  have hx : GeneralLinearGroup.reindex _ e x = G * integralGL E _ k :=
    Units.ext <| by
      rw [Units.val_mul, IsUnit.unit_spec, ← hk]
      simp [GeneralLinearGroup.reindex_apply]
  have hMD : G * integralGL E _ M =
      GeneralLinearGroup.reindex _ e (x * (g : GL ι 𝔸ᶠ[E]) * x⁻¹) * G :=
    Units.ext <| by
      rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec, hD, coe_integralGL]
      exact hM
  refine ⟨GeneralLinearGroup.reindex _ e.symm (k⁻¹ * M * k), ?_, fun g' hg hHg ↦ ?_⟩
  · -- Conjugating `x g x⁻¹ = G M G⁻¹` back by `x = G k` gives `g = k⁻¹ M k`.
    have hg : GeneralLinearGroup.reindex _ e (g : GL ι 𝔸ᶠ[E]) =
        integralGL E _ (k⁻¹ * M * k) := calc
      _ = (GeneralLinearGroup.reindex _ e x)⁻¹ * GeneralLinearGroup.reindex _ e
          (x * (g : GL ι 𝔸ᶠ[E]) * x⁻¹) * GeneralLinearGroup.reindex _ e x := by
        simp only [map_mul, map_inv]
        group
      _ = integralGL E _ (k⁻¹ * M * k) := by
        rw [eq_mul_inv_of_mul_eq hMD.symm, hx]
        simp only [map_mul, map_inv]
        group
    rw [← (GeneralLinearGroup.reindex _ e).symm_apply_apply (g : GL ι 𝔸ᶠ[E]), hg,
      GeneralLinearGroup.symm_reindex]
    simp only [integralGL_def, GeneralLinearGroup.reindex_map]
  · -- In `GL`, the reduction of `k⁻¹ M k` is `k⁻¹ k = 1`, as `M` reduces to `1`.
    have hM1 : GeneralLinearGroup.map g' M = 1 :=
      Units.ext (by rw [GeneralLinearGroup.val_map_apply, Units.val_one]; exact hred g' hg hHg)
    rw [← GeneralLinearGroup.val_map_apply, ← GeneralLinearGroup.reindex_map]
    simp only [map_mul, map_inv, hM1, mul_one, inv_mul_cancel, map_one, Units.val_one]

/-- **Congruence levels inside the stabiliser of a glued lattice.** Let `V` span the glued lattice
for `u`, `a`, `π`, with `π` a split squarefree witness along `P`. Let `h` be a point of
`residueLevel E (X ⊕ Unit) w ⊥`, that is, a point of `K₀` for `X ⊕ Unit` that reduces to `1` at
a family of places `wᵢ` with `wᵢ, conj wᵢ ∉ P`, and let the last row of `h` be congruent to that
of `1` modulo `π`. Then the finite part of `σ(h) = x⁻¹ diag(h, 1) x` (`besselLeviSection`) lies
in `K₀` and reduces to `1` at the `wᵢ`. -/
theorem SpansGluedLattice.finitePart_besselLeviSection_mem_residueLevel
    (hV : V.SpansGluedLattice Y u a π) {P : Finset (HeightOneSpectrum (𝓞 E))}
    (hπ : IsSplitSquarefree P π) {κ : Type*} {w : κ → HeightOneSpectrum (𝓞 E)}
    (hw : ∀ i, w i ∉ P ∧ (w i).conjPlace ∉ P) {h : finiteAdelicUnitaryGroup E (X ⊕ Unit)}
    (hh : h ∈ residueLevel E (X ⊕ Unit) w ⊥)
    (hrow : ∀ j, (↑π⁻¹ : 𝔸ᶠ[E]) * ((h : GL (X ⊕ Unit) 𝔸ᶠ[E]).val - 1) (.inr ()) j ∈
      integralAdeles (𝓞 E) E) :
    finitePart E s (V.besselLeviSection Y (ofFinite E 1 h)) ∈ residueLevel E ι w ⊥ := by
  obtain ⟨hhK, hres⟩ := mem_residueLevel_iff.1 hh
  obtain ⟨⟨H, hH⟩, hHh⟩ := (integralAdelicUnitaryGroupEquiv E _).surjective ⟨h, hhK⟩
  obtain rfl : h = integralAdelicUnitaryGroupEquiv E _ ⟨H, hH⟩ := by rw [hHh]
  rw [Subtype.coe_eta, integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv,
    Subgroup.mem_bot] at hres
  set p : integralAdeles (𝓞 E) E := ⟨π, hπ.mem_integralAdeles⟩
  have hrow' (j : X ⊕ Unit) : p ∣ (H.val - 1) (.inr ()) j := by
    refine ⟨⟨_, hrow j⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, ← mul_assoc, Units.mul_inv, one_mul,
      coe_integralAdelicUnitaryGroupEquiv]
    rcases j with j | j <;> simp [integralGL_apply]
  obtain ⟨B, hB, hred⟩ := hV.exists_finitePart_besselLeviSection_eq rfl (hπ.isCoprime rfl) hH hrow'
  have hBK := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.2 ⟨B, hB.symm⟩
  have hBu : B ∈ unitarySubgroup _ :=
    integralGL_mem_finiteAdelicUnitaryGroup_iff.1 (hB ▸ Subtype.property _)
  have hσ : (⟨_, hBK⟩ : integralAdelicUnitaryGroup E ι) =
      integralAdelicUnitaryGroupEquiv E ι ⟨B, hBu⟩ := Subtype.ext <| Subtype.ext <|
    hB.trans (coe_integralAdelicUnitaryGroupEquiv (E := E) (ι := ι) ⟨B, hBu⟩).symm
  refine mem_residueLevel_iff.2 ⟨hBK, ?_⟩
  rw [hσ, integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv, Subgroup.mem_bot]
  funext i
  have hg : IsUnit (((IsLocalRing.residue _).comp (integralProj E (w i))) (p * star p)) :=
    (hπ.isUnit_integralProj_mul_star (p := p) rfl (hw i).1 (hw i).2).map
      (IsLocalRing.residue _)
  have hHi := congrFun hres i
  -- Both reductions at `wᵢ` are the reduction along the composite `Ô → 𝒪_{wᵢ} → k_{wᵢ}`.
  rw [integralGLResiduePi_apply, Pi.one_apply, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp] at hHi ⊢
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_map_apply, Units.val_one]
  refine hred _ hg ?_
  rw [← GeneralLinearGroup.val_map_apply, hHi, Units.val_one]

/-- **Integral points of the definite block stabilise a glued lattice.** Let `V` span the glued
lattice for `u`, `a`, `π`, with `π` a split squarefree witness along `P`. For an integral
finite point `h` of the unitary group of `X ⊕ Unit` whose last row is congruent to that of `1`
modulo `π`, the finite part `σ(h)_f` of `σ(h) = x⁻¹ diag(h, 1) x` (`besselLeviSection`) lies in
`K₀`; equivalently, `x_f σ(h)_f x_f⁻¹` stabilises the closure `x_f Ô^n` of the lattice of `V`. -/
theorem SpansGluedLattice.finitePart_besselLeviSection_mem_integralAdelicUnitaryGroup
    (hV : V.SpansGluedLattice Y u a π) {P : Finset (HeightOneSpectrum (𝓞 E))}
    (hπ : IsSplitSquarefree P π) {h : finiteAdelicUnitaryGroup E (X ⊕ Unit)}
    (hh : h ∈ integralAdelicUnitaryGroup E (X ⊕ Unit))
    (hrow : ∀ j, (↑π⁻¹ : 𝔸ᶠ[E]) * ((h : GL (X ⊕ Unit) 𝔸ᶠ[E]).val - 1) (.inr ()) j ∈
      integralAdeles (𝓞 E) E) :
    finitePart E s (V.besselLeviSection Y (ofFinite E 1 h)) ∈ integralAdelicUnitaryGroup E ι :=
  -- The case of the empty family of places.
  residueLevel_le_integralAdelicUnitaryGroup E ι _ _ <|
    hV.finitePart_besselLeviSection_mem_residueLevel hπ (w := Empty.elim) Empty.rec
      (mem_residueLevel_iff.2 ⟨hh, Subgroup.mem_bot.2 (Subsingleton.elim _ _)⟩) hrow

end FramedHermitianSpace

end TauCeti
