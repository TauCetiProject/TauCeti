/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import TauCeti.Algebra.Colimit.Ring.Basic
public import TauCeti.RingTheory.TensorProduct.DirectLimit
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Category.Ring.DirectLimit
import TauCeti.Algebra.Colimit.Ring.Cofinal

/-!
# Algebra maps from finitely presented algebras into directed colimits

Let `B i` be a directed system of `A`-algebras, indexed by a nonempty directed preorder, with
`A`-algebra transition maps `f i j`, and let `DirectLimit B f` be its colimit, an `A`-algebra.
This file shows that `Hom_A(S, -)` commutes with this colimit when `S` is finitely presented:

* an `A`-algebra map from a finitely presented `S` into the colimit factors through some stage,
  and so does one from an `S` of finite type when the transition maps are injective;
* two `A`-algebra maps from an `A`-algebra `S` of finite type into a stage that agree in the
  colimit already agree at a later stage.

Combining these with the equivalence `(colim B i) ⊗[A] M ≃ₐ[A] colim (B i ⊗[A] M)` of
`TauCeti.directLimitLeft`, maps from a finitely presented
`A`-algebra `S` into `(colim B i) ⊗[A] M` descend to some `B i ⊗[A] M`, uniquely up to passing to
a later stage. In base change form, every `R`-algebra map `R ⊗[A] S → R ⊗[A] M`, for
`R = colim B i`, is the base change of a `B i`-algebra map `B i ⊗[A] S → B i ⊗[A] M`, and two such
maps with the same base change agree at a later stage. For `S` and `M` finite étale this is the
full faithfulness half of the statement that finite étale algebras over a directed colimit of
rings are the directed 2-colimit of finite étale algebras over the stages.

Over the base ring `ℤ`, the factorization statement also applies to Mathlib's `Ring.DirectLimit`:
for a directed system of commutative rings `G i` indexed by a nonempty directed preorder, a ring
homomorphism from a finitely presented ring into `Ring.DirectLimit G f` factors through some stage.

Mathlib proves the first two statements for colimit cocones in `Under R` over `CommRingCat`
(`RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit` and
`RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit`, in
`Mathlib/Algebra/Category/Ring/FinitePresentation.lean`); the proofs here follow the same plan for
the concrete colimit `DirectLimit` of a directed system of algebras.

## Main results

* `TauCeti.DirectLimit.Algebra.exists_eq_comp_of_finitePresentation`: an `A`-algebra map from a
  finitely presented `A`-algebra into a directed colimit of `A`-algebras factors through some
  stage.
* `TauCeti.DirectLimit.Algebra.exists_eq_comp_of_finiteType`: if the transition maps are
  injective, the same holds for an `A`-algebra of finite type.
* `RingHom.exists_of_comp_eq_of_finitePresentation`: for a directed system of commutative rings
  indexed by a nonempty directed preorder, a ring homomorphism from a finitely presented ring into
  `Ring.DirectLimit G f` factors through some stage.
* `TauCeti.DirectLimit.Algebra.exists_comp_eq_comp_of_finiteType`: two `A`-algebra maps from an
  `A`-algebra of finite type into a stage which agree in the colimit agree at a later stage.
* `TauCeti.DirectLimit.Algebra.exists_eq_rTensor_comp_of_finitePresentation`,
  `TauCeti.DirectLimit.Algebra.exists_rTensor_comp_eq_rTensor_comp_of_finiteType`: the same two
  statements for maps `S → (colim B i) ⊗[A] M`.
* `TauCeti.DirectLimit.Algebra.exists_restrictScalars_comp_rTensor_eq_of_finitePresentation`,
  `TauCeti.DirectLimit.Algebra.exists_rTensor_comp_restrictScalars_eq_of_finiteType`: descent
  and eventual equality of maps between base changes `R ⊗[A] S → R ⊗[A] M`, for `S` finitely
  presented.

* `RingHom.exists_of_comp_eq_of_finitePresentation_of_comp_algebraMap` descends a map from a
  finitely presented algebra over a chosen stage, compatibly with the base. It adapts the
  factorization over `ℤ` in `RingHom.exists_of_comp_eq_of_finitePresentation` by restricting
  to the cofinal tail over the chosen stage. Compatibility over the base gives a section after
  base change to that later stage, and the factorization equation recovers the section over
  the colimit.
* `AlgHom.exists_section_of_finitePresentation` states this descent for sections of base changes,
  with the compatibility square on pure tensors.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 1.2.9.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace DirectLimit.Algebra

open _root_.DirectLimit.Algebra

section Semiring

variable {A ι : Type*} [CommSemiring A] [Preorder ι] {B : ι → Type*} [∀ i, Semiring (B i)]
  [∀ i, Algebra A (B i)] {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι] {S : Type*} [Semiring S] [Algebra A S]

/-- Two `A`-algebra maps from an `A`-algebra of finite type into a stage of a directed colimit of
`A`-algebras which agree in the colimit already agree at a later stage. -/
theorem exists_comp_eq_comp_of_finiteType [Algebra.FiniteType A S] {j : ι}
    {ψ₁ ψ₂ : S →ₐ[A] B j} (h : (of B f j).comp ψ₁ = (of B f j).comp ψ₂) :
    ∃ k, ∃ hjk : j ≤ k, (f j k hjk).comp ψ₁ = (f j k hjk).comp ψ₂ := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A S).FG)
  -- Each of the finitely many generators is equalized at some later stage.
  have hgen (x : s) : ∃ k, ∃ hjk : j ≤ k, f j k hjk (ψ₁ x) = f j k hjk (ψ₂ x) := by
    have hx := congr($h x)
    simp only [AlgHom.comp_apply, DirectLimit.Algebra.of_apply] at hx
    obtain ⟨k, hk₁, _, hk⟩ := Quotient.eq.mp hx
    exact ⟨k, hk₁, hk⟩
  choose k hjk hk using hgen
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le k
  obtain ⟨l, hjl, hl₀l⟩ := exists_ge_ge j l₀
  have hkl (x : s) : k x ≤ l := (hl₀ x).trans hl₀l
  refine ⟨l, hjl, AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦ ?_⟩
  simp only [AlgHom.comp_apply]
  rw [← DirectedSystem.map_map' f (hjk ⟨x, hx⟩) (hkl ⟨x, hx⟩), hk]
  exact DirectedSystem.map_map' f _ _ _

/-- An `A`-algebra map from an `A`-algebra of finite type into a directed colimit of `A`-algebras
with injective transition maps factors through some stage. Without injectivity, finite type is
not enough: see `exists_eq_comp_of_finitePresentation`. -/
theorem exists_eq_comp_of_finiteType (hf : ∀ i j h, Function.Injective (f i j h))
    [Algebra.FiniteType A S] (φ : S →ₐ[A] DirectLimit B f) :
    ∃ i, ∃ ψ : S →ₐ[A] B i, φ = (of B f i).comp ψ := by
  -- The images of finitely many generators of `S` come from a common stage `i`.
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := S)
  choose j x hx using fun y : s ↦ DirectLimit.exists_eq_mk _ (φ y)
  obtain ⟨i, hi⟩ := Finite.exists_le j
  have hrange : φ.range ≤ (of B f i).range := by
    rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨f _ i (hi ⟨y, hy⟩) (x ⟨y, hy⟩), (_root_.DirectLimit.Algebra.of_f _ _).trans
      (hx ⟨y, hy⟩).symm⟩
  -- As the transition maps are injective, so is `B i → colim B`, and `φ` lifts along it.
  let e := AlgEquiv.ofInjective (of B f i) (DirectLimit.mk_injective (f · · ·) hf i)
  refine ⟨i, e.symm.toAlgHom.comp (φ.codRestrict _ fun y ↦ hrange ⟨y, rfl⟩),
    AlgHom.ext fun y ↦ (congrArg Subtype.val (e.apply_symm_apply ⟨φ y, hrange ⟨y, rfl⟩⟩)).symm⟩

variable (M : Type*) [Semiring M] [Algebra A M]

open _root_.Algebra.TensorProduct

/-- Two `A`-algebra maps from an `A`-algebra `S` of finite type into a base change `B j ⊗[A] M`
which agree in `(colim B i) ⊗[A] M` already agree in `B k ⊗[A] M` for some `k ≥ j`. -/
theorem exists_rTensor_comp_eq_rTensor_comp_of_finiteType [Algebra.FiniteType A S] {j : ι}
    {ψ₁ ψ₂ : S →ₐ[A] B j ⊗[A] M}
    (h : (rTensor M (of B f j)).comp ψ₁ = (rTensor M (of B f j)).comp ψ₂) :
    ∃ k, ∃ hjk : j ≤ k, (rTensor M (f j k hjk)).comp ψ₁ = (rTensor M (f j k hjk)).comp ψ₂ :=
  exists_comp_eq_comp_of_finiteType <| by
    simpa only [← AlgHom.comp_assoc, directLimitLeft_comp_rTensor_of] using
      congr((directLimitLeft f M).toAlgHom.comp $h)

end Semiring

section CommSemiring

variable {A ι : Type*} [CommSemiring A] [Preorder ι] {B : ι → Type*} [∀ i, CommSemiring (B i)]
  [∀ i, Algebra A (B i)] {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι] {S : Type*} [Semiring S] [Algebra A S]
  (M : Type*) [Semiring M] [Algebra A M]

open _root_.Algebra.TensorProduct

/-- A map of `R`-algebras `R ⊗[A] S → R ⊗[A] M` fixes `r ⊗ₜ 1`, the image of `r` under the
algebra map. -/
private theorem map_tmul_one {R : Type*} [CommSemiring R] [Algebra A R]
    (Ψ : R ⊗[A] S →ₐ[R] R ⊗[A] M) (r : R) : Ψ (r ⊗ₜ 1) = r ⊗ₜ 1 := by
  simpa using Ψ.commutes r

/-- **Eventual equality of maps between base changes.** If two `B j`-algebra maps
`Ψ₁ Ψ₂ : B j ⊗[A] S → B j ⊗[A] M`, for `S` of finite type over `A`, have the same base change to
`R = colim B i`, then they have the same base change to `B k` for some `k ≥ j`. -/
theorem exists_rTensor_comp_restrictScalars_eq_of_finiteType [Algebra.FiniteType A S] {j : ι}
    {Ψ₁ Ψ₂ : B j ⊗[A] S →ₐ[B j] B j ⊗[A] M}
    (h : (rTensor M (of B f j)).comp (Ψ₁.restrictScalars A) =
      (rTensor M (of B f j)).comp (Ψ₂.restrictScalars A)) :
    ∃ k, ∃ hjk : j ≤ k, (rTensor M (f j k hjk)).comp (Ψ₁.restrictScalars A) =
      (rTensor M (f j k hjk)).comp (Ψ₂.restrictScalars A) := by
  -- Compare the restrictions along `S → B j ⊗[A] S`; `AlgHom.comp` is definitionally
  -- associative and `restrictScalars A` of an `A`-algebra map is that map, so `hk` is the second
  -- hypothesis of `Algebra.TensorProduct.ext`.
  obtain ⟨k, hjk, hk⟩ := exists_rTensor_comp_eq_rTensor_comp_of_finiteType M
    (ψ₁ := (Ψ₁.restrictScalars A).comp includeRight)
    (ψ₂ := (Ψ₂.restrictScalars A).comp includeRight) congr(AlgHom.comp $h includeRight)
  refine ⟨k, hjk, Algebra.TensorProduct.ext (AlgHom.ext fun b ↦ ?_) hk⟩
  simp only [AlgHom.comp_apply, includeLeft_apply, AlgHom.coe_restrictScalars', map_tmul_one]

end CommSemiring

section CommRing

variable {A ι : Type*} [CommRing A] [Preorder ι] {B : ι → Type*} [∀ i, CommSemiring (B i)]
  [∀ i, Algebra A (B i)] {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι] {S : Type*} [Semiring S] [Algebra A S]
  (M : Type*) [CommSemiring M] [Algebra A M]

open _root_.Algebra.TensorProduct

/-- An `A`-algebra map from a finitely presented `A`-algebra into a directed colimit of
`A`-algebras factors through some stage. -/
theorem exists_eq_comp_of_finitePresentation [Algebra.FinitePresentation A S]
    (φ : S →ₐ[A] DirectLimit B f) : ∃ i, ∃ ψ : S →ₐ[A] B i, φ = (of B f i).comp ψ := by
  classical
  obtain ⟨n, π, hπ, s, hs⟩ := Algebra.FinitePresentation.out (R := A) (A := S)
  rw [AlgHom.toRingHom_eq_coe] at hs
  -- Lift the images of the generators to a common stage `i`.
  choose j x hx using fun k : Fin n ↦ DirectLimit.exists_eq_mk _ (φ (π (MvPolynomial.X k)))
  obtain ⟨i, hji⟩ := Finite.exists_le j
  let ψ₀ : MvPolynomial (Fin n) A →ₐ[A] B i := MvPolynomial.aeval fun k ↦ f (j k) i (hji k) (x k)
  have hψ₀ : (of B f i).comp ψ₀ = φ.comp π := MvPolynomial.algHom_ext fun k ↦ by
    simp [ψ₀, hx]
  -- Each of the finitely many relations dies at some later stage.
  have hrel (r : s) : ∃ m, ∃ him : i ≤ m, f i m him (ψ₀ r) = 0 := by
    have hr : π r = 0 := RingHom.mem_ker.mp (hs ▸ Ideal.subset_span r.property)
    obtain ⟨m, him, hm⟩ := (DirectLimit.exists_eq_zero (f := (f · · ·)) ⟨i, ψ₀ r⟩).mp <| by
      simpa [hr] using congr($hψ₀ r)
    exact ⟨m, him, hm⟩
  choose m him hm using hrel
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le m
  obtain ⟨l, hil, hl₀l⟩ := exists_ge_ge i l₀
  have hml (r : s) : m r ≤ l := (hl₀ r).trans hl₀l
  have hker : RingHom.ker (π : MvPolynomial (Fin n) A →+* S) ≤
      RingHom.ker ((f i l hil).comp ψ₀ : MvPolynomial (Fin n) A →+* B l) := by
    rw [← hs, Ideal.span_le]
    intro r hr
    simp [← DirectedSystem.map_map' f (him ⟨r, hr⟩) (hml ⟨r, hr⟩), hm]
  -- The map `MvPolynomial (Fin n) A → B l` descends to `S ≃ MvPolynomial (Fin n) A ⧸ ker π`.
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  have he : e.symm.toAlgHom.comp π =
      Ideal.Quotient.mkₐ A (RingHom.ker (π : MvPolynomial (Fin n) A →+* S)) :=
    AlgHom.ext fun _ ↦ Ideal.quotientKerAlgEquivOfSurjective_symm_apply hπ _
  refine ⟨l, (Ideal.Quotient.liftₐ _ _ fun a ha ↦ RingHom.mem_ker.mp (hker ha)).comp
    e.symm.toAlgHom, (AlgHom.cancel_right hπ).mp ?_⟩
  -- Both sides become `(of B f l).comp ((f i l hil).comp ψ₀)`.
  simp only [← hψ₀, ← of_comp_f hil, AlgHom.comp_assoc, he, Ideal.Quotient.liftₐ_comp]

/-- An `A`-algebra map from a finitely presented `A`-algebra `S` into the base change
`(colim B i) ⊗[A] M` factors through some `B i ⊗[A] M`. -/
theorem exists_eq_rTensor_comp_of_finitePresentation [Algebra.FinitePresentation A S]
    (φ : S →ₐ[A] DirectLimit B f ⊗[A] M) :
    ∃ i, ∃ ψ : S →ₐ[A] B i ⊗[A] M, φ = (rTensor M (of B f i)).comp ψ := by
  obtain ⟨i, ψ, hψ⟩ :=
    exists_eq_comp_of_finitePresentation ((directLimitLeft f M).toAlgHom.comp φ)
  refine ⟨i, ψ, ?_⟩
  rw [← directLimitLeft_symm_comp_of, AlgHom.comp_assoc, ← hψ, ← AlgHom.comp_assoc,
    AlgEquiv.symm_comp, AlgHom.id_comp]

/-- **Descent of maps between base changes.** Let `R = colim B i`. Every `R`-algebra map
`Φ : R ⊗[A] S → R ⊗[A] M`, for `S` finitely presented over `A`, is the base change of a
`B i`-algebra map `Ψ : B i ⊗[A] S → B i ⊗[A] M` for some `i`: the two agree on the image of
`B i ⊗[A] S`, which generates `R ⊗[A] S` as an `R`-algebra. -/
theorem exists_restrictScalars_comp_rTensor_eq_of_finitePresentation
    [Algebra.FinitePresentation A S]
    (Φ : DirectLimit B f ⊗[A] S →ₐ[DirectLimit B f] DirectLimit B f ⊗[A] M) :
    ∃ i, ∃ Ψ : B i ⊗[A] S →ₐ[B i] B i ⊗[A] M,
      (Φ.restrictScalars A).comp (rTensor S (of B f i)) =
        (rTensor M (of B f i)).comp (Ψ.restrictScalars A) := by
  obtain ⟨i, ψ, hψ⟩ :=
    exists_eq_rTensor_comp_of_finitePresentation M ((Φ.restrictScalars A).comp includeRight)
  refine ⟨i, AlgHom.liftEquiv A (B i) S _ ψ,
    Algebra.TensorProduct.ext (AlgHom.ext fun b ↦ ?_) (AlgHom.ext fun s ↦ ?_)⟩
  · simp only [AlgHom.comp_apply, includeLeft_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.coe_restrictScalars', map_tmul_one]
  · simpa [-DirectLimit.Algebra.of_apply] using congr($hψ s)

end CommRing

end DirectLimit.Algebra

end TauCeti

namespace RingHom

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {G : ι → Type*}
  [∀ i, CommRing (G i)] {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]

/-- Let `G i` be a directed system of commutative rings, indexed by a nonempty directed preorder,
with transition maps `f i j`, and let `S` be a finitely presented ring (a finitely presented
`ℤ`-algebra). Then every ring homomorphism `g : S →+* Ring.DirectLimit G f` factors through some
stage: `g = (Ring.DirectLimit.of G f i).comp g'` for some `i` and some `g' : S →+* G i`. This is
the surjectivity half of the statement that `Hom(S, -)` commutes with directed colimits for a
finitely presented ring `S`. -/
theorem exists_of_comp_eq_of_finitePresentation {S : Type*} [CommRing S]
    [Algebra.FinitePresentation ℤ S] (g : S →+* Ring.DirectLimit G (f · · ·)) :
    ∃ i, ∃ g' : S →+* G i, (Ring.DirectLimit.of G (f · · ·) i).comp g' = g := by
  -- View `G` as a directed system of `ℤ`-algebras, identify the two colimits along
  -- `ringEquivOfEq`, and apply `exists_eq_comp_of_finitePresentation` over the base ring `ℤ`.
  let F i j (hij : i ≤ j) : G i →ₐ[ℤ] G j := (f i j hij).toIntAlgHom
  have hF i j hij x : F i j hij x = f i j hij x := (f i j hij).toIntAlgHom_apply x
  have : DirectedSystem G (F · · ·) := by
    simpa only [F, RingHom.toIntAlgHom_coe] using (inferInstance : DirectedSystem G (f · · ·))
  set e := TauCeti.Ring.DirectLimit.ringEquivOfEq hF with he
  obtain ⟨i, ψ, hψ⟩ := TauCeti.DirectLimit.Algebra.exists_eq_comp_of_finitePresentation
    (e.toRingHom.comp g).toIntAlgHom
  refine ⟨i, ψ, RingHom.ext fun a ↦ e.injective ?_⟩
  simpa [he] using (congr($hψ a)).symm

end RingHom

section Stage

open Ring.DirectLimit CategoryTheory
open TauCeti.Ring.DirectLimit (diagram ringEquivOfIsCofinal
  ringEquivOfIsCofinal_symm_apply_of ringEquivOfEq ringEquivOfEq_of)

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {G : ι → Type*}
  [∀ i, CommRing (G i)] {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]
  {i : ι} {S : Type*} [Semiring S] [Algebra (G i) S] [Algebra.FinitePresentation (G i) S]

/-- A map from a finitely presented algebra over stage `i` to the direct limit that extends
the canonical map from stage `i` factors through a later stage `j`, extending the transition
map from `i` to `j`. This gives section descent as in Kedlaya and Liu, *Relative p-adic Hodge
theory: foundations*, Remark 1.2.9. -/
theorem RingHom.exists_of_comp_eq_of_finitePresentation_of_comp_algebraMap
    (g : S →+* Ring.DirectLimit G (f · · ·))
    (hg : g.comp (algebraMap (G i) S) = of G (f · · ·) i) :
    ∃ j, ∃ hij : i ≤ j, ∃ g' : S →+* G j,
      (of G (f · · ·) j).comp g' = g ∧ g'.comp (algebraMap (G i) S) = f i j hij := by
  let F := diagram f
  let (j : Set.Ici i) : Algebra (G i) (G j) := F.tailAlgebra i j
  let T := F.tailTransition i
  have : DirectedSystem (fun j : Set.Ici i ↦ F.obj j) (F.tailTransition i · · ·) :=
    inferInstance
  have hT (j k : Set.Ici i) (hjk : j ≤ k) (x : G j) : T j k hjk x = f j k hjk x := by
    rw [Functor.tailTransition_apply]
    exact DFunLike.congr_fun (CommRingCat.hom_ofHom (f j k hjk)) x
  have hcofinal : IsCofinal (Set.Ici i) := fun j ↦
    let ⟨k, hik, hjk⟩ := exists_ge_ge i j
    ⟨k, hik, hjk⟩
  let e := (ringEquivOfIsCofinal (f := f) hcofinal).symm.trans (ringEquivOfEq hT)
  have he (j : Set.Ici i) (x : G j) :
      e (of G (f · · ·) j x) = DirectLimit.Algebra.of _ T j x := by
    rw [RingEquiv.trans_apply, ringEquivOfIsCofinal_symm_apply_of, ringEquivOfEq_of]
    simp only [DirectLimit.Ring.of_apply, DirectLimit.Algebra.of_apply]
  have halg (j : Set.Ici i) : algebraMap (G i) (G j) = f i j j.property :=
    RingHom.algebraMap_toAlgebra _
  have hg₀ (a : G i) : (e.toRingHom.comp g) (algebraMap (G i) S a) = algebraMap (G i) _ a := by
    have ha : g (algebraMap (G i) S a) = of G (f · · ·) i a :=
      (RingHom.comp_apply ..).symm.trans (DFunLike.congr_fun hg a)
    -- Compute the two scalar maps in the tail colimit using its initial stage.
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      ha, he ⟨i, le_rfl⟩]
    rw [← (DirectLimit.Algebra.of _ T ⟨i, le_rfl⟩).commutes, halg]
    exact congrArg _ (DirectedSystem.map_self' f a).symm
  let g₀ : S →ₐ[G i] _ := { toRingHom := e.toRingHom.comp g, commutes' := hg₀ }
  obtain ⟨j, g', h⟩ := TauCeti.DirectLimit.Algebra.exists_eq_comp_of_finitePresentation g₀
  refine ⟨j, j.property, g'.toRingHom, RingHom.ext fun x ↦ e.injective ?_, ?_⟩
  · have hx := DFunLike.congr_fun h x
    have h₀ : g₀ x = e (g x) := by
      simp only [g₀, AlgHom.coe_mk, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [h₀, AlgHom.comp_apply] at hx
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, he]
    exact hx.symm
  · exact RingHom.ext fun x ↦ (g'.commutes x).trans (DFunLike.congr_fun (halg j) x)

open Algebra.TensorProduct

local notation "R∞" => Ring.DirectLimit G (f · · ·)

/-- For `S` finitely presented over `G i`, every algebra section of its base change to the
colimit descends to a stage `j ≥ i`. The two composites in the base-change square agree on
pure tensors, which additively generate the base change. This is section descent in
Kedlaya and Liu, *Relative p-adic Hodge theory: foundations*, Remark 1.2.9. -/
theorem AlgHom.exists_section_of_finitePresentation :
    (fun [_base : Algebra (G i) R∞] ↦
      ∀ σ : R∞ ⊗[G i] S →ₐ[R∞] R∞, ∃ j, ∃ hij : i ≤ j,
        (fun [_stage : Algebra (G i) (G j)] ↦
          ∃ σ' : G j ⊗[G i] S →ₐ[G j] G j, ∀ (a : G j) (x : S),
            of G (f · · ·) j (σ' (a ⊗ₜ x)) = σ (of G (f · · ·) j a ⊗ₜ x))
          (_stage := (f i j hij).toAlgebra))
      (_base := (of G (f · · ·) i).toAlgebra) := by
  let : Algebra (G i) R∞ := (of G (f · · ·) i).toAlgebra
  intro σ
  let ψ := (AlgHom.liftEquiv (G i) R∞ S R∞).symm σ
  have hψ : ψ.toRingHom.comp (algebraMap (G i) S) = of G (f · · ·) i :=
    RingHom.ext fun x ↦ (RingHom.comp_apply ..).trans
      ((ψ.commutes x).trans (DFunLike.congr_fun (RingHom.algebraMap_toAlgebra _) x))
  obtain ⟨j, hij, g, hg, hgbase⟩ := ψ.toRingHom
    |>.exists_of_comp_eq_of_finitePresentation_of_comp_algebraMap hψ
  let : Algebra (G i) (G j) := (f i j hij).toAlgebra
  let ψ' : S →ₐ[G i] G j :=
    { toRingHom := g
      commutes' x := by
        rw [RingHom.algebraMap_toAlgebra]
        exact (RingHom.comp_apply ..).symm.trans (DFunLike.congr_fun hgbase x) }
  refine ⟨j, hij, AlgHom.liftEquiv (G i) (G j) S (G j) ψ', fun a x ↦ ?_⟩
  have hσ : AlgHom.liftEquiv (G i) R∞ S R∞ ψ = σ := Equiv.apply_symm_apply _ _
  have hx : of G (f · · ·) j (ψ' x) = ψ x :=
    (RingHom.comp_apply ..).symm.trans (DFunLike.congr_fun hg x)
  rw [← hσ, AlgHom.liftEquiv_tmul, AlgHom.liftEquiv_tmul]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, hx]

end Stage
