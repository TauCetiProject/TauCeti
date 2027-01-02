/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.FieldIntersection
import TauCeti.Algebra.Module.ProjectiveLattice.Descent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Valuation.Kernel
import TauCeti.RingTheory.WittVector.Quotient.Basic
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Witt vector lattices over an intersection of perfect fields

Let `M` be a field of characteristic `p` and let `K`, `L` be perfect subfields of `M`. We
show that a `W(M)`-lattice in `W(M)[1/p]ⁿ` which is defined over `W(K)` and over `W(L)` is defined
over `W(K ∩ L)`. In other words, the Witt vector affine Grassmannian of `GL_n` preserves
intersections of perfect fields
(`TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections`). We deduce the same for the affine
flag variety.

For the proof, let `Λ` and `Λ'` be the lattices over `W(K)` and `W(L)`, and let `N` be the lattice
of the vectors over `W(K ∩ L)[1/p]` which lie in `Λ`, or equivalently in `Λ'`. The inclusion of
`W(K) ⊗ N` in `Λ` is given by a square matrix over `W(K)`. If its reduction modulo `p` were not
invertible, then its kernel would contain a nonzero vector `c` with coordinates in `K ∩ L`, by
`Matrix.exists_ne_zero_mulVec_eq_zero_of_map`. For a lift `v ∈ N` of `c` the vector `v / p` would
lie in `Λ`, and hence in `N`, which contradicts `c ≠ 0`.

## Main results

* `TauCeti.AffineGrassmannian.exists_awayNatCastBaseChange_eq_and_eq`: a lattice over `W(K)` and a
  lattice over `W(L)` with the same base change to `W(M)` come from a lattice over `W(K ∩ L)`.
* `TauCeti.AffineGrassmannian.preservesFieldIntersections_perfectAlgebraWittLatticeFunctor`,
  `TauCeti.AffineGrassmannian.preservesFieldIntersections_wittFlags`: the affine Grassmannian and
  the affine flag variety preserve intersections of perfect fields.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), §1, for the Witt vector affine Grassmannian.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Lattice

variable {ι : Type*} {K₀ K L M : Type*} [Field K₀] [Field K] [Field L] [Field M]
  {α : K₀ →+* K} {β : K₀ →+* L} {φ : K →+* M} {ψ : L →+* M}

/-- Two lattices `g • W(K)^ι` and `g' • W(L)^ι` with the same base change to `W(M)` have the same
inclusion matrices from a lattice `x • W(K₀)^ι`, up to an invertible matrix over `W(M)`. -/
private theorem exists_GL_map_eq_mul_map [Fintype ι] [DecidableEq ι] (hαβ : φ.comp α = ψ.comp β)
    {x : GL ι (Localization.Away (p : 𝕎 K₀))} {g : GL ι (Localization.Away (p : 𝕎 K))}
    {g' : GL ι (Localization.Away (p : 𝕎 L))}
    (hg : GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ)) g •
        standard (𝕎 M) (Localization.Away (p : 𝕎 M)) ι =
      GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map ψ)) g' •
        standard (𝕎 M) (Localization.Away (p : 𝕎 M)) ι)
    {U : Matrix ι ι (𝕎 K)} {U' : Matrix ι ι (𝕎 L)}
    (hU : U.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K))) =
      ↑(g⁻¹ * GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map α)) x))
    (hU' : U'.map (algebraMap (𝕎 L) (Localization.Away (p : 𝕎 L))) =
      ↑(g'⁻¹ * GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map β)) x)) :
    ∃ V : GL ι (𝕎 M), U.map (WittVector.map φ) = V * U'.map (WittVector.map ψ) := by
  obtain ⟨V, hV⟩ := smul_standard_eq_smul_standard_iff.1 hg
  refine ⟨V, Matrix.map_injective
    (FaithfulSMul.algebraMap_injective (𝕎 M) (Localization.Away (p : 𝕎 M))) ?_⟩
  -- The images of `x` over `W(M)[1/p]` through `K` and `L` agree.
  have hx : GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ))
      (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map α)) x) =
      GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map ψ))
        (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map β)) x) := by
    simp only [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      ← Localization.awayNatCastMap_comp, ← WittVector.map_comp, hαβ]
  have hφU : (U.map (WittVector.map φ)).map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M))) =
      (U.map (algebraMap (𝕎 K) _)).map (Localization.awayNatCastMap p (WittVector.map φ)) := by
    ext; simp
  have hψU' : (U'.map (WittVector.map ψ)).map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M))) =
      (U'.map (algebraMap (𝕎 L) _)).map (Localization.awayNatCastMap p (WittVector.map ψ)) := by
    ext; simp
  dsimp only
  rw [Matrix.map_mul, hφU, hψU', hU, hU', ← GeneralLinearGroup.val_map_apply,
    ← GeneralLinearGroup.val_map_apply, ← GeneralLinearGroup.val_map_apply, hV, ← Units.val_mul]
  simp only [map_mul, map_inv, hx]
  group

variable [CharP K p]

/-- Let `U` and `U'` be square matrices over `W(K)` and `W(L)` which differ over `W(M)` by an
invertible matrix. If the reduction of `U` modulo `p` kills no nonzero vector over the intersection
`K₀` of `K` and `L`, then `U` is invertible. -/
private theorem isUnit_det_of_map_eq_mul_map [Fintype ι] [DecidableEq ι]
    (h : ∀ a b, φ a = ψ b → ∃ c, α c = a ∧ β c = b) {U : Matrix ι ι (𝕎 K)} {U' : Matrix ι ι (𝕎 L)}
    {V : GL ι (𝕎 M)} (hV : U.map (WittVector.map φ) = V * U'.map (WittVector.map ψ))
    (hU : ∀ c : ι → K₀, U.map WittVector.constantCoeff *ᵥ (α ∘ c) = 0 → c = 0) :
    IsUnit U.det := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ fun h₀ ↦ ?_
  have hdet : (U.map (WittVector.constantCoeff (p := p))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, WittVector.constantCoeff_apply, h₀]
  -- The reductions of `U` and `U'` have the same kernel over `M`.
  have hφU : (U.map WittVector.constantCoeff).map φ =
      (U.map (WittVector.map φ)).map WittVector.constantCoeff := by
    ext; simp [WittVector.constantCoeff_apply]
  have hψU' : (U'.map WittVector.constantCoeff).map ψ =
      (U'.map (WittVector.map ψ)).map WittVector.constantCoeff := by
    ext; simp [WittVector.constantCoeff_apply]
  have hVinj : Function.Injective (V.val.map (WittVector.constantCoeff (p := p))).mulVec :=
    mulVec_injective_of_isUnit (V.isUnit.map (WittVector.constantCoeff (p := p)).mapMatrix)
  obtain ⟨c, hc, hUc, -⟩ := exists_ne_zero_mulVec_eq_zero_of_map h
    (A := U.map WittVector.constantCoeff) (B := U'.map WittVector.constantCoeff)
    (fun c ↦ by
      rw [hφU, hψU', hV, Matrix.map_mul, ← mulVec_mulVec]
      exact hVinj.eq_iff' (mulVec_zero _))
    (exists_mulVec_eq_zero_iff.2 (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]))
  exact hc (by ext; simp [hU c hUc])

variable [CharP K₀ p] [PerfectRing K₀ p] [PerfectRing K p]

/-- Let `Λ = g • W(K)^ι` be a lattice such that the vectors over `W(K₀)[1/p]` in `Λ` form the
lattice `x • W(K₀)^ι`, and let `U` be the matrix of the inclusion of the latter in `Λ`. A vector
over `K₀` which is killed by the reduction of `U` modulo `p` is zero. -/
private theorem eq_zero_of_mulVec_eq_zero [Fintype ι] [DecidableEq ι]
    {x : GL ι (Localization.Away (p : 𝕎 K₀))} {g : GL ι (Localization.Away (p : 𝕎 K))}
    (hx : ∀ v, v ∈ x • standard (𝕎 K₀) (Localization.Away (p : 𝕎 K₀)) ι ↔
      (Localization.awayNatCastMap p (WittVector.map α)).compLeft ι v ∈
        g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι)
    {U : Matrix ι ι (𝕎 K)}
    (hU : U.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K))) =
      ↑(g⁻¹ * GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map α)) x))
    {c : ι → K₀} (hc : U.map WittVector.constantCoeff *ᵥ (α ∘ c) = 0) : c = 0 := by
  -- The Teichmüller lift `t` of `c` satisfies `U t = p y` for some vector `y`.
  let t : ι → 𝕎 K₀ := WittVector.teichmuller p ∘ c
  have hy (i : ι) : (p : 𝕎 K) ∣ (U *ᵥ (WittVector.map α ∘ t)) i := by
    have ht : WittVector.constantCoeff ∘ WittVector.map α ∘ t = α ∘ c := by
      ext; simp [t, WittVector.constantCoeff_apply]
    rw [← WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius K p),
      ← WittVector.constantCoeff_apply, RingHom.map_mulVec, ht, hc, Pi.zero_apply]
  choose y hy using hy
  have hu₀ : IsUnit (algebraMap (𝕎 K₀) (Localization.Away (p : 𝕎 K₀)) p) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hu : IsUnit (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) p) :=
    IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨s, hs⟩ : ∃ s : ι → Localization.Away (p : 𝕎 K₀), (p : 𝕎 K₀) • s = algebraMap _ _ ∘ t :=
    ⟨hu₀.unit⁻¹ • (algebraMap _ _ ∘ t), by
      rw [← algebraMap_smul (Localization.Away (p : 𝕎 K₀)), Units.smul_def, smul_smul,
        hu₀.mul_val_inv, one_smul]⟩
  -- Hence `t / p` has integral coordinates.
  have hsx : (x : Matrix ι ι _) *ᵥ s ∈ x • standard (𝕎 K₀) (Localization.Away (p : 𝕎 K₀)) ι := by
    rw [hx, mem_GL_smul, mem_standard]
    refine fun i ↦ ⟨y i, hu.mul_left_cancel ?_⟩
    have hF : (p : 𝕎 K) • (Localization.awayNatCastMap p (WittVector.map α)).compLeft ι
        ((x : Matrix ι ι _) *ᵥ s) =
        (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map α)) x).val *ᵥ
          (algebraMap (𝕎 K) _ ∘ WittVector.map α ∘ t) := by
      have hF := Localization.compLeft_awayNatCastMap_smul p (WittVector.map α) (p : 𝕎 K₀)
        ((x : Matrix ι ι _) *ᵥ s)
      rw [map_natCast] at hF
      rw [← hF, ← mulVec_smul, hs]
      ext j
      simp [RingHom.map_mulVec, Function.comp_def]
    calc _ = algebraMap (𝕎 K) _ ((U *ᵥ (WittVector.map α ∘ t)) i) := by rw [hy, map_mul]
      _ = ((↑g⁻¹ : Matrix ι ι _) *ᵥ (GeneralLinearGroup.map _ x).val *ᵥ
          (algebraMap (𝕎 K) _ ∘ WittVector.map α ∘ t)) i := by
        rw [RingHom.map_mulVec, hU, Units.val_mul, mulVec_mulVec]
      _ = _ := by rw [← hF, mulVec_smul, Pi.smul_apply, Algebra.smul_def]
  rw [mem_GL_smul, GeneralLinearGroup.inv_mulVec_mulVec, mem_standard] at hsx
  refine funext fun i ↦ ?_
  obtain ⟨b, hb⟩ := hsx i
  have hbt : p * b = t i :=
    FaithfulSMul.algebraMap_injective _ (Localization.Away (p : 𝕎 K₀)) <| by
      rw [map_mul, hb, ← Algebra.smul_def]
      exact congrFun hs i
  simpa [t] using (WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius K₀ p) _).2
    ⟨b, hbt.symm⟩

omit [CharP K₀ p] [PerfectRing K₀ p] in
/-- **Lattices over an intersection of perfect fields.** Let `K` and `L` be perfect fields of
characteristic `p` with maps to a field `M`, and let `K₀` be their intersection in `M`. A
`W(K)`-lattice and a `W(L)`-lattice with the same base change to `W(M)` are the base changes of a
`W(K₀)`-lattice. -/
theorem exists_awayNatCastBaseChange_eq_and_eq [Finite ι] [PerfectRing L p]
    (h : ∀ a b, φ a = ψ b ↔ ∃ c, α c = a ∧ β c = b)
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K)) (ι → Localization.Away (p : 𝕎 K))}
    {Λ' : ProjectiveLattice (𝕎 L) (Localization.Away (p : 𝕎 L)) (ι → Localization.Away (p : 𝕎 L))}
    (hΛ : Λ.awayNatCastBaseChange (WittVector.map φ) =
      Λ'.awayNatCastBaseChange (WittVector.map ψ)) :
    ∃ N : ProjectiveLattice (𝕎 K₀) (Localization.Away (p : 𝕎 K₀))
        (ι → Localization.Away (p : 𝕎 K₀)),
      N.awayNatCastBaseChange (WittVector.map α) = Λ ∧
        N.awayNatCastBaseChange (WittVector.map β) = Λ' := by
  classical
  have := Fintype.ofFinite ι
  have hαβ : φ.comp α = ψ.comp β := RingHom.ext fun c ↦ (h _ _).2 ⟨c, rfl, rfl⟩
  have : CharP K₀ p := (RingHom.charP_iff_charP α p).2 ‹_›
  have : CharP L p := (RingHom.charP_iff_charP β p).1 ‹_›
  have : CharP M p := (RingHom.charP_iff_charP φ p).1 ‹_›
  have : PerfectRing K₀ p := .of_forall_eq_iff (α := (α : K₀ →* K)) (β := (β : K₀ →* L))
    (φ := (φ : K →* M)) (ψ := (ψ : L →* M)) α.injective (frobenius_inj M p) h
  have hα (a : 𝕎 K₀) : (p : 𝕎 K) ∣ WittVector.map α a → (p : 𝕎 K₀) ∣ a :=
    (WittVector.natCast_dvd_map_iff (CharP.cast_eq_zero K₀ p) α.injective).1
  have hψ (a : 𝕎 L) : (p : 𝕎 M) ∣ WittVector.map ψ a → (p : 𝕎 L) ∣ a :=
    (WittVector.natCast_dvd_map_iff (CharP.cast_eq_zero L p) ψ.injective).1
  -- `N` consists of the vectors whose images lie in `Λ`, or equivalently in `Λ'`.
  obtain ⟨N, hN⟩ := exists_forall_mem_iff_compLeft_mem (WittVector.map α) hα Λ
  have hcomp : (N.awayNatCastBaseChange (WittVector.map α)).awayNatCastBaseChange
      (WittVector.map φ) = (N.awayNatCastBaseChange (WittVector.map β)).awayNatCastBaseChange
        (WittVector.map ψ) := by
    simp only [← awayNatCastBaseChange_comp, ← WittVector.map_comp, hαβ]
  have hNα : N.awayNatCastBaseChange (WittVector.map α) ≤ Λ := by
    rw [← toSubmodule_le_toSubmodule, toSubmodule_awayNatCastBaseChange_le_iff]
    exact fun v hv ↦ (hN v).1 hv
  have hNβ : N.awayNatCastBaseChange (WittVector.map β) ≤ Λ' := by
    rw [← awayNatCastBaseChange_le_awayNatCastBaseChange_iff _ hψ, ← hΛ, ← hcomp]
    exact awayNatCastBaseChange_mono _ hNα
  suffices hle : Λ ≤ N.awayNatCastBaseChange (WittVector.map α) by
    obtain rfl := hNα.antisymm hle
    exact ⟨N, rfl, awayNatCastBaseChange_injective _ hψ (hcomp.symm.trans hΛ)⟩
  -- Choose bases of the three lattices.
  obtain ⟨x, rfl⟩ := exists_GL_smul_standard_eq (.powers (p : 𝕎 K₀)) N
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (.powers (p : 𝕎 K)) Λ
  obtain ⟨g', rfl⟩ := exists_GL_smul_standard_eq (.powers (p : 𝕎 L)) Λ'
  simp only [awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard] at hNα hNβ hΛ ⊢
  rw [← ProjectiveLattice.smul_le_smul_iff g⁻¹, inv_smul_smul, ← mul_smul,
    smul_standard_le_standard_iff] at hNα
  rw [← ProjectiveLattice.smul_le_smul_iff g'⁻¹, inv_smul_smul, ← mul_smul,
    smul_standard_le_standard_iff] at hNβ
  obtain ⟨U, hU⟩ := hNα
  obtain ⟨U', hU'⟩ := hNβ
  obtain ⟨V, hV⟩ := exists_GL_map_eq_mul_map hαβ hΛ hU hU'
  have hdet : IsUnit U.det := isUnit_det_of_map_eq_mul_map (fun a b ↦ (h a b).1) hV
    fun c hc ↦ eq_zero_of_mulVec_eq_zero hN hU hc
  have hU : GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))
      (GeneralLinearGroup.mk'' U hdet) =
        g⁻¹ * GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map α)) x :=
    Units.ext <| by
      rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'', hU]
  rw [← ProjectiveLattice.smul_le_smul_iff g⁻¹, inv_smul_smul, ← mul_smul, ← hU,
    map_smul_standard]

end Lattice

section Functor

variable {k : Type u} [CommRing k] {n : ℕ}

variable (p k n) in
/-- **The Witt vector affine Grassmannian of `GL_n` preserves intersections of perfect fields.** -/
theorem preservesFieldIntersections_perfectAlgebraWittLatticeFunctor :
    PreservesFieldIntersections (perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  exists_map_eq {K L M} hK hL hM φ ψ Λ Λ' h := by
    have := hM.nontrivial
    obtain ⟨K₀, hK₀, α, β, hαβ, hmem⟩ := PerfectFpAlgCat.exists_isField_isPullback hK hL φ ψ
    obtain ⟨K₀, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK₀
    obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨L, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hL
    obtain ⟨M, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hM
    simp only [perfectAlgebraWittLatticeFunctor_map_apply] at h
    obtain ⟨N, hN, hN'⟩ := exists_awayNatCastBaseChange_eq_and_eq
      (α := α.hom.hom.toRingHom) (β := β.hom.hom.toRingHom) hmem h
    exact ⟨_, hK₀, α, β, N, hαβ.w, hN, hN'⟩

variable (p k n) in
/-- **The Witt vector affine flag variety of `GL_n` preserves intersections of perfect fields.** -/
theorem preservesFieldIntersections_wittFlags :
    PreservesFieldIntersections (wittFlags.{w} p k n).toFunctor :=
  (PreservesFieldIntersections.pi fun _ ↦
    preservesFieldIntersections_perfectAlgebraWittLatticeFunctor p k n).of_isFieldwiseEmbedding
      (isFieldwiseEmbedding_wittFlags_ι p k n)

end Functor

end TauCeti.AffineGrassmannian
