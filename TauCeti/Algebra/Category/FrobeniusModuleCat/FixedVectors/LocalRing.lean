/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Semilinear.FixedPoints
import TauCeti.RingTheory.LocalRing.Frobenius.FixedVectors
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Fixed vectors of étale Frobenius modules over a complete local ring

Let `O` be a complete local ring with finitely generated maximal ideal and algebraically closed
residue field of characteristic `p`, let `φ` be an endomorphism of `O` which lifts the
`p ^ f`-power Frobenius of the residue field, with `f ≠ 0`, and let `c : A →+* O` be injective with
image the fixed ring `O^{φ = 1}`. The case of `ℤ_[p] → W(k)` for an algebraically closed field `k`
is Fontaine's description of étale `φ`-modules over `W(k)`.

A finite projective linearized Frobenius module `M` over `(O, φ)` has a basis of fixed vectors
(`TauCeti.FrobeniusModuleCat.exists_basis_frobenius_eq`). So `M^{F = 1}` is a finite free
`A`-module of the rank of `M`, and `O ⊗_A M^{F = 1} → M` is an isomorphism. The functor
`M ↦ M^{F = 1}` is fully faithful on these modules. It preserves surjections of finite modules,
projective or not.

## Main results

* `TauCeti.FrobeniusModuleCat.exists_basis_frobenius_eq`: a basis of fixed vectors of `M`.
* `TauCeti.FrobeniusModuleCat.free_fixedVectors`, `TauCeti.FrobeniusModuleCat.finite_fixedVectors`,
  `TauCeti.FrobeniusModuleCat.finrank_fixedVectors`: `M^{F = 1}` is finite free over `A`, of the
  rank of `M` over `O`.
* `TauCeti.FrobeniusModuleCat.isIso_fixedVectorsComparison_of_residue_eq_pow`: the comparison
  `O ⊗_A M^{F = 1} → M` is an isomorphism.
* `TauCeti.FrobeniusModuleCat.fixedVectors_map_bijective_of_residue_eq_pow`: full faithfulness.
* `TauCeti.FrobeniusModuleCat.fixedVectors_map_surjective`: a surjection `M ⟶ N` of finite
  modules induces a surjection on fixed vectors.

## References

* J.-M. Fontaine, *Représentations p-adiques des corps locaux I*, in *The Grothendieck
  Festschrift II*, Progr. Math. 87, Birkhäuser, 1990, §A.1.2.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1.
-/

public section

noncomputable section

open CategoryTheory Function IsLocalRing Module

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  {p f : ℕ} [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)] {φ : O →+* O}
  (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
  (M : FrobeniusModuleCat φ) [Module.Finite O M.carrier] [Module.Projective O M.carrier]

include h𝔪 hf hφ

/-- A finite projective linearized Frobenius module over a complete local ring `O` with finitely
generated maximal ideal, algebraically closed residue field of characteristic `p` and a lift of the
`p ^ f`-power Frobenius, `f ≠ 0`, has a basis of fixed vectors. -/
theorem exists_basis_frobenius_eq :
    ∃ b : Basis (Fin (finrank O M.carrier)) O M.carrier, ∀ i, M.frobenius (b i) = b i := by
  have : Fact p.Prime := ⟨TauCeti.IsLocalRing.prime_of_residue_eq_pow hf hφ⟩
  -- `O` is Noetherian, so the finite module `M` is complete
  have : IsNoetherianRing (O ⧸ maximalIdeal O) :=
    inferInstanceAs (IsNoetherianRing (ResidueField O))
  have : IsNoetherianRing O := Ideal.isNoetherianRing_of_isAdicComplete _ h𝔪
  have : IsAdicComplete (maximalIdeal O) M.carrier := .of_finite _ _
  exact LinearMap.exists_basis_isFixedPt_of_residue_eq_pow h𝔪 hf hφ M.span_range_frobenius

section

variable {A : Type v} [CommRing A] {c : A →+* O} (hc : ∀ a, φ (c a) = c a) (hinj : Injective c)
  (hfix : ∀ s, φ s = s → s ∈ c.range)

include hinj hfix

/-- The fixed vectors of `M` form a free module over the ring `A = O^{φ = 1}` of constants. -/
theorem free_fixedVectors : Module.Free A ((fixedVectors c hc).obj M) :=
  have ⟨b, hb⟩ := M.exists_basis_frobenius_eq h𝔪 hf hφ
  have ⟨t, _⟩ := exists_basis_fixedVectors hc b hinj hfix hb
  .of_basis t

/-- The fixed vectors of `M` form a finite module over the ring `A = O^{φ = 1}` of constants. -/
theorem finite_fixedVectors : Module.Finite A ((fixedVectors c hc).obj M) :=
  have ⟨b, hb⟩ := M.exists_basis_frobenius_eq h𝔪 hf hφ
  have ⟨t, _⟩ := exists_basis_fixedVectors hc b hinj hfix hb
  .of_basis t

/-- The rank of `M^{F = 1}` over the ring `A = O^{φ = 1}` of constants is the rank of `M`. -/
theorem finrank_fixedVectors :
    finrank A ((fixedVectors c hc).obj M) = finrank O M.carrier := by
  obtain ⟨b, hb⟩ := M.exists_basis_frobenius_eq h𝔪 hf hφ
  obtain ⟨t, _⟩ := exists_basis_fixedVectors hc b hinj hfix hb
  have := c.domain_nontrivial
  rw [finrank_eq_card_basis t, Fintype.card_fin]

/-- The comparison `O ⊗_A M^{F = 1} → M` is an isomorphism. -/
theorem isIso_fixedVectorsComparison_of_residue_eq_pow : IsIso (M.fixedVectorsComparison c hc) :=
  have ⟨b, hb⟩ := M.exists_basis_frobenius_eq h𝔪 hf hφ
  isIso_fixedVectorsComparison hc b hinj hfix hb

/-- Every `A`-linear map `M^{F = 1} → N^{F = 1}` is induced by a unique morphism `M ⟶ N`. -/
theorem fixedVectors_map_bijective_of_residue_eq_pow (N : FrobeniusModuleCat φ) :
    Bijective fun g : M ⟶ N ↦ (fixedVectors c hc).map g :=
  have ⟨b, hb⟩ := M.exists_basis_frobenius_eq h𝔪 hf hφ
  fixedVectors_map_bijective hc b hinj hfix hb N

end

omit [Module.Projective O M.carrier] in
variable {M} in
/-- A surjective morphism `M ⟶ N` of finite linearized Frobenius modules induces a surjection
`M^{F = 1} → N^{F = 1}` on fixed vectors, over any ring of constants. -/
theorem fixedVectors_map_surjective {A : Type v} [CommRing A] {c : A →+* O}
    (hc : ∀ a, φ (c a) = c a) {N : FrobeniusModuleCat φ} {g : M ⟶ N}
    (hg : Surjective g.hom.f) : Surjective ((fixedVectors c hc).map g) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := LinearMap.exists_isFixedPt_apply_eq_of_residue_eq_pow h𝔪 hf hφ
    (Φ := M.frobenius) (Ψ := N.frobenius) (g := g.hom.f.hom) hg (map_frobenius g)
    (N.frobenius_fixedVectorsι c hc y)
  obtain ⟨x, rfl⟩ := (M.mem_range_fixedVectorsι_iff c hc).2 hx
  exact ⟨x, N.fixedVectorsι_injective c hc ((fixedVectorsι_map c hc g x).trans hxy)⟩

end TauCeti.FrobeniusModuleCat
