/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FunctorOfLattices
public import TauCeti.AlgebraicGeometry.Sites.Perfect
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.Module.ProjectiveLattice.Descent
import TauCeti.Algebra.Module.ProjectiveLattice.Pi
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Pi

/-!
# Fpqc descent for Witt vector lattices

Let `p` be a prime. The Witt vector affine Grassmannian of `GL_n` of Bhatt and Scholze sends a
perfect ring `A` with `p = 0` to the set of finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`. We
prove that this functor is a sheaf for the fpqc topology on perfect affine schemes: for perfect
rings `A → B₁, …, Bₘ` with `A → ∏ Bₖ` faithfully flat, a family of lattices over the `W(Bₖ)` whose
pullbacks to the `W(Bₖ ⊗[A] Bₗ)` agree comes from a unique lattice over `W(A)`.

The map `W(A) → W(B)` is in general not known to be flat, only flat modulo every power of `p`, so
this is not an instance of faithfully flat descent of modules. It works because a lattice in
`W(B)[1/p]ⁿ` contains `p ^ m W(B)ⁿ` for some `m`, and because `W(B ⊗[A] B)` is `W(B) ⊗[W(A)] W(B)`
modulo `p` (`TauCeti.ProjectiveLattice.existsUnique_awayNatCastBaseChange_eq`).

Base change of lattices is moreover injective along every injective map out of a perfect ring, flat
or not. In particular, a lattice is determined by its pullback along any map of perfect affine
schemes for which the ring map is injective.

## Main declarations

* `TauCeti.AffineGrassmannian.isPerfectFpAlgebra_le_isReducedFpAlgebra`: perfect rings with `p = 0`
  are reduced.
* `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor p n`: the functor of `W(A)`-lattices in
  `W(A)[1/p]ⁿ` on perfect rings with `p = 0`.
* `TauCeti.AffineGrassmannian.injective_perfectWittLatticeFunctor_map`: base change along an
  injective map of perfect rings is injective on lattices.
* `TauCeti.AffineGrassmannian.existsUnique_perfectWittLatticeFunctor_map_eq`: descent of lattices
  along finite families of maps of perfect rings with faithfully flat product.
* `TauCeti.AffineGrassmannian.isSheaf_perfectWittLatticeFunctor`: the functor is an fpqc sheaf.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §4 and §8. They prove descent of vector bundles for the finer v-topology.
-/

public section

open CategoryTheory Opposite TensorProduct

namespace TauCeti.AffineGrassmannian

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- A perfect ring in which `p = 0` is reduced. -/
theorem isPerfectFpAlgebra_le_isReducedFpAlgebra :
    isPerfectFpAlgebra.{u} p ≤ isReducedFpAlgebra p := fun A hA ↦ by
  obtain ⟨hA, h0⟩ := isPerfectFpAlgebra_iff.mp hA
  have hp : p.Prime := Fact.out
  exact isReducedFpAlgebra_iff.mpr ⟨(isReduced_iff_pow_one_lt p hp.one_lt).mpr fun x hx ↦
    (PerfectRing.bijective_frobenius (p := p)).injective
      (hx.trans (zero_pow hp.ne_zero).symm), h0⟩

/-- For a perfect ring `A` with `p = 0`, `W(A)` embeds in `W(A)[1/p]`. -/
private theorem faithfulSMul_localizationAway (A : Type*) [CommRing A] [PerfectRing A p]
    (h : (p : A) = 0) : FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A)) :=
  have key (A' : (isReducedFpAlgebra p).FullSubcategory) :
      FaithfulSMul (WittVector p A'.obj) (Localization.Away (p : WittVector p A'.obj)) :=
    inferInstance
  key ⟨.of A, isPerfectFpAlgebra_le_isReducedFpAlgebra _ (isPerfectFpAlgebra_iff.mpr ⟨‹_›, h⟩)⟩

/-- For a perfect ring `A` with `p = 0`, `W(A)` embeds in `W(A)[1/p]`. -/
instance (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    FaithfulSMul (WittVector p A.obj) (Localization.Away (p : WittVector p A.obj)) :=
  have h := isPerfectFpAlgebra_iff.mp A.property
  have := h.1
  faithfulSMul_localizationAway A.obj h.2

section Ring

variable {ι : Type*} [Finite ι] {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))]
  [FaithfulSMul (WittVector p (S ⊗[R] S)) (Localization.Away (p : WittVector p (S ⊗[R] S)))]

/-- **Descent of Witt vector lattices along a faithfully flat map** `R → S` of perfect rings of
characteristic `p`. -/
private theorem existsUnique_awayNatCastBaseChange_map_eq [CharP R p] [PerfectRing R p]
    [CharP S p] [PerfectRing S p] [Module.FaithfullyFlat R S]
    (Λ : ProjectiveLattice (WittVector p S) (Localization.Away (p : WittVector p S))
      (ι → Localization.Away (p : WittVector p S)))
    (h : Λ.awayNatCastBaseChange (WittVector.map (algebraMap S (S ⊗[R] S))) =
      Λ.awayNatCastBaseChange (WittVector.map
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).toRingHom)) :
    ∃! Λ₀ : ProjectiveLattice (WittVector p R) (Localization.Away (p : WittVector p R))
      (ι → Localization.Away (p : WittVector p R)),
      Λ₀.awayNatCastBaseChange (WittVector.map (algebraMap R S)) = Λ := by
  let := (WittVector.map (p := p) (algebraMap R S)).toAlgebra
  let := (WittVector.map (p := p) (algebraMap R (S ⊗[R] S))).toAlgebra
  let i₁ : WittVector p S →ₐ[WittVector p R] WittVector p (S ⊗[R] S) :=
    { WittVector.map (algebraMap S (S ⊗[R] S)) with
      commutes' r := (RingHom.congr_fun (WittVector.map_comp _ _) r).symm }
  let i₂ : WittVector p S →ₐ[WittVector p R] WittVector p (S ⊗[R] S) :=
    { WittVector.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).toRingHom with
      commutes' r := (RingHom.congr_fun (WittVector.map_comp _ _) r).symm.trans <|
        congrArg (WittVector.map · r) (Algebra.TensorProduct.includeRight.comp_algebraMap) }
  have hfrobR := surjective_frobenius R p
  have hfrobS := surjective_frobenius S p
  have := WittVector.faithfullyFlat_quotient_span_natCast p (R := R) (A := S) (fun _ ↦ rfl)
    hfrobS hfrobR
  exact ProjectiveLattice.existsUnique_awayNatCastBaseChange_eq (i₁ := i₁) (i₂ := i₂)
    (WittVector.bijective_quotSMulTop_map_productMap p (fun _ ↦ rfl) (fun _ ↦ rfl) hfrobS hfrobS
      (fun _ ↦ rfl) (fun _ ↦ rfl)) Λ h

end Ring

section Family

variable {ι : Type*} [Finite ι] {R : Type*} [CommRing R] {κ : Type*} [Finite κ] {B : κ → Type*}
  [∀ k, CommRing (B k)] [∀ k, Algebra R (B k)]
  [∀ k, FaithfulSMul (WittVector p (B k)) (Localization.Away (p : WittVector p (B k)))]
  [∀ k l, FaithfulSMul (WittVector p (B k ⊗[R] B l))
    (Localization.Away (p : WittVector p (B k ⊗[R] B l)))]

/-- Let `Λ` be a lattice over `W(∏ Bₖ)` with components `Λ k` over `W(Bₖ)`. The two pullbacks of
`Λ` to `W((∏ Bₖ) ⊗ (∏ Bₖ))` agree if those of `Λ k` and `Λ l` to `W(Bₖ ⊗ Bₗ)` do. -/
private theorem awayNatCastBaseChange_includeLeft_eq_includeRight
    [FaithfulSMul (WittVector p ((∀ k, B k) ⊗[R] ∀ k, B k))
      (Localization.Away (p : WittVector p ((∀ k, B k) ⊗[R] ∀ k, B k)))]
    {Λ : ProjectiveLattice (WittVector p (∀ k, B k))
      (Localization.Away (p : WittVector p (∀ k, B k)))
      (ι → Localization.Away (p : WittVector p (∀ k, B k)))}
    (h : ∀ k l,
      (Λ.awayNatCastBaseChange (WittVector.map (Pi.evalRingHom B k))).awayNatCastBaseChange
        (WittVector.map (algebraMap (B k) (B k ⊗[R] B l))) =
      (Λ.awayNatCastBaseChange (WittVector.map (Pi.evalRingHom B l))).awayNatCastBaseChange
        (WittVector.map (Algebra.TensorProduct.includeRight (R := R) (A := B k)).toRingHom)) :
    Λ.awayNatCastBaseChange (WittVector.map (algebraMap (∀ k, B k) ((∀ k, B k) ⊗[R] ∀ k, B k))) =
      Λ.awayNatCastBaseChange (WittVector.map
        (Algebra.TensorProduct.includeRight (R := R) (A := ∀ k, B k)).toRingHom) := by
  have hπ := WittVector.bijective_pi_map (p := p)
    (Algebra.TensorProduct.bijective_pi_map_evalAlgHom R B B)
  -- It suffices to compare the components over the factors `Bₖ ⊗ Bₗ`.
  refine (ProjectiveLattice.existsUnique_forall_awayNatCastBaseChange_eq hπ _).unique
    (fun _ ↦ rfl) fun ⟨k, l⟩ ↦ ?_
  have e₁ : (Algebra.TensorProduct.map (Pi.evalAlgHom R B k) (Pi.evalAlgHom R B l)).toRingHom.comp
      (algebraMap (∀ k, B k) ((∀ k, B k) ⊗[R] ∀ k, B k)) =
      (algebraMap (B k) (B k ⊗[R] B l)).comp (Pi.evalRingHom B k) := by
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply]
  have e₂ : (Algebra.TensorProduct.map (Pi.evalAlgHom R B k) (Pi.evalAlgHom R B l)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := R) (A := ∀ k, B k)).toRingHom =
      (Algebra.TensorProduct.includeRight (R := R) (A := B k)).toRingHom.comp
        (Pi.evalRingHom B l) := by
    ext x
    simp
  have := h k l
  rw [← ProjectiveLattice.awayNatCastBaseChange_comp,
    ← ProjectiveLattice.awayNatCastBaseChange_comp, ← WittVector.map_comp, ← WittVector.map_comp,
    ← e₁, ← e₂, WittVector.map_comp, WittVector.map_comp,
    ProjectiveLattice.awayNatCastBaseChange_comp, ProjectiveLattice.awayNatCastBaseChange_comp]
    at this
  exact this.symm

/-- **Descent of Witt vector lattices along a finite family** of maps `R → Bₖ` of perfect rings with
`R → ∏ Bₖ` faithfully flat, where `R` has characteristic `p`. -/
private theorem existsUnique_forall_awayNatCastBaseChange_map_eq [CharP R p] [PerfectRing R p]
    [∀ k, PerfectRing (B k) p] [Module.FaithfullyFlat R (∀ k, B k)]
    (Λ : ∀ k, ProjectiveLattice (WittVector p (B k)) (Localization.Away (p : WittVector p (B k)))
      (ι → Localization.Away (p : WittVector p (B k))))
    (h : ∀ k l, (Λ k).awayNatCastBaseChange (WittVector.map (algebraMap (B k) (B k ⊗[R] B l))) =
      (Λ l).awayNatCastBaseChange (WittVector.map
        (Algebra.TensorProduct.includeRight (R := R) (A := B k)).toRingHom)) :
    ∃! Λ₀ : ProjectiveLattice (WittVector p R) (Localization.Away (p : WittVector p R))
      (ι → Localization.Away (p : WittVector p R)),
      ∀ k, Λ₀.awayNatCastBaseChange (WittVector.map (algebraMap R (B k))) = Λ k := by
  have : CharP (∀ k, B k) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R (∀ k, B k)) p
  have : PerfectRing (∀ k, B k) p :=
    ⟨Function.Bijective.piMap fun k ↦ PerfectRing.bijective_frobenius⟩
  have h0 : (p : (∀ k, B k) ⊗[R] ∀ k, B k) = 0 := by
    rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
  have := faithfulSMul_localizationAway (∀ k, B k) (CharP.cast_eq_zero (∀ k, B k) p)
  have := faithfulSMul_localizationAway ((∀ k, B k) ⊗[R] ∀ k, B k) h0
  obtain ⟨Λ', hΛ', hunique⟩ := ProjectiveLattice.existsUnique_forall_awayNatCastBaseChange_eq
    (WittVector.bijective_pi_map (p := p) (f := Pi.evalRingHom B) Function.bijective_id) Λ
  obtain ⟨Λ₀, hΛ₀, hunique₀⟩ := existsUnique_awayNatCastBaseChange_map_eq (R := R) Λ'
    (awayNatCastBaseChange_includeLeft_eq_includeRight fun k l ↦ by rw [hΛ', hΛ', h])
  have hcomp (M : ProjectiveLattice (WittVector p R) (Localization.Away (p : WittVector p R))
      (ι → Localization.Away (p : WittVector p R))) (k : κ) :
      M.awayNatCastBaseChange (WittVector.map (algebraMap R (B k))) =
        (M.awayNatCastBaseChange (WittVector.map (algebraMap R (∀ k, B k)))).awayNatCastBaseChange
          (WittVector.map (Pi.evalRingHom B k)) := by
    rw [← ProjectiveLattice.awayNatCastBaseChange_comp, ← WittVector.map_comp]
    exact congrArg (fun f ↦ M.awayNatCastBaseChange (WittVector.map f)) (RingHom.ext fun _ ↦ rfl)
  exact ⟨Λ₀, fun k ↦ by rw [hcomp, hΛ₀, hΛ'],
    fun M hM ↦ hunique₀ _ (hunique _ fun k ↦ by rw [← hcomp, hM])⟩

end Family

variable (p n) in
/-- The points of the Witt vector affine Grassmannian of `GL_n`: a perfect ring `A` with `p = 0`
goes to the type of finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`, and a ring map to base change
of lattices. This is the restriction of `TauCeti.AffineGrassmannian.wittLatticeFunctor` to perfect
rings. An abbreviation so that the lattice structure is available on its values. -/
noncomputable abbrev perfectWittLatticeFunctor :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ Type u :=
  ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙ wittLatticeFunctor p n

variable (p n) in
/-- Over the zero ring there is exactly one lattice. -/
private theorem subsingleton_and_nonempty_obj (A : (isPerfectFpAlgebra.{u} p).FullSubcategory)
    [Subsingleton A.obj] : Subsingleton ((perfectWittLatticeFunctor p n).obj A) ∧
      Nonempty ((perfectWittLatticeFunctor p n).obj A) := by
  have : Subsingleton (WittVector p A.obj) :=
    ⟨fun x y ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : Subsingleton (Localization.Away (p : WittVector p A.obj)) :=
    (algebraMap (WittVector p A.obj) _).codomain_trivial
  -- By definition, the functor sends `A` to the lattices in the zero module over `W(A)`.
  have h : Unique (ProjectiveLattice (WittVector p A.obj)
    (Localization.Away (p : WittVector p A.obj))
    (Fin n → Localization.Away (p : WittVector p A.obj))) := inferInstance
  exact ⟨h.instSubsingleton, ⟨h.default⟩⟩

/-- Base change of Witt vector lattices along an injective map of perfect rings is injective: a
lattice over `W(A)` is determined by its base change to `W(B)`. -/
theorem injective_perfectWittLatticeFunctor_map {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (f : A ⟶ B) (hf : Function.Injective f.hom.hom) :
    Function.Injective ((perfectWittLatticeFunctor p n).map f) := by
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp A.property
  rcases subsingleton_or_nontrivial A.obj with hA | hA
  · have := (subsingleton_and_nonempty_obj p n A).1
    exact Function.injective_of_subsingleton _
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA0
  refine ProjectiveLattice.awayNatCastBaseChange_injective (WittVector.map f.hom.hom)
    fun a ⟨b, hb⟩ ↦ ?_
  rw [← WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius A.obj p)]
  -- `p` divides the image of `a`, whose zeroth coordinate `f a₀` therefore vanishes.
  refine hf ?_
  rw [map_zero, ← WittVector.map_coeff, hb, ← WittVector.constantCoeff_apply, map_mul,
    map_natCast, (isPerfectFpAlgebra_iff.mp B.property).2, zero_mul]

/-- **Descent of Witt vector lattices.** Let `f k : A ⟶ B k` be finitely many maps of perfect rings
with `A → ∏ B k` faithfully flat. A family of lattices `Λ k` over the `W(B k)` which agree after
base change along any `g₁ : B k ⟶ C` and `g₂ : B l ⟶ C` with `f k ≫ g₁ = f l ≫ g₂` comes from a
unique lattice over `W(A)`. -/
theorem existsUnique_perfectWittLatticeFunctor_map_eq {κ : Type*} [_root_.Finite κ]
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {B : κ → (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).FaithfullyFlat)
    (Λ : ∀ k, (perfectWittLatticeFunctor p n).obj (B k))
    (h : ∀ k l (C : (isPerfectFpAlgebra.{u} p).FullSubcategory) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C),
      f k ≫ g₁ = f l ≫ g₂ → (perfectWittLatticeFunctor p n).map g₁ (Λ k) =
        (perfectWittLatticeFunctor p n).map g₂ (Λ l)) :
    ∃! Λ₀, ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ₀ = Λ k := by
  classical
  let := fun k ↦ (f k).hom.hom.toAlgebra
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp A.property
  rcases subsingleton_or_nontrivial A.obj with hA | hA
  · -- Over the zero ring there is exactly one lattice.
    have (k : κ) : Subsingleton (B k).obj := (algebraMap A.obj (B k).obj).codomain_trivial
    obtain ⟨_, _⟩ := subsingleton_and_nonempty_obj p n A
    have (k : κ) := (subsingleton_and_nonempty_obj p n (B k)).1
    exact ⟨Classical.arbitrary _, fun k ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  have : Module.FaithfullyFlat A.obj (∀ k, (B k).obj) := (faithfullyFlat_pi_iff_module _).mp hf
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA0
  have (k : κ) : PerfectRing (B k).obj p := (isPerfectFpAlgebra_iff.mp (B k).property).1
  -- The rings `B k ⊗[A] B l` are perfect, so the hypothesis applies to them.
  let C (k l : κ) : (isPerfectFpAlgebra.{u} p).FullSubcategory :=
    ⟨.of ((B k).obj ⊗[A.obj] (B l).obj),
      isPerfectFpAlgebra.tensorProduct A.property (B k).property (B l).property⟩
  have (k l : κ) : FaithfulSMul (WittVector p ((B k).obj ⊗[A.obj] (B l).obj))
      (Localization.Away (p : WittVector p ((B k).obj ⊗[A.obj] (B l).obj))) :=
    have h := isPerfectFpAlgebra_iff.mp (C k l).property
    have := h.1
    faithfulSMul_localizationAway ((B k).obj ⊗[A.obj] (B l).obj) h.2
  refine existsUnique_forall_awayNatCastBaseChange_map_eq (R := A.obj) (B := fun k ↦ (B k).obj) Λ
    fun k l ↦ ?_
  refine h k l (C k l) (ObjectProperty.homMk (CommRingCat.ofHom (algebraMap _ _)))
    (ObjectProperty.homMk (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)) ?_
  ext a
  exact (Algebra.TensorProduct.includeRight.commutes a).symm

variable (p n) in
/-- **The Witt vector affine Grassmannian of `GL_n` is an fpqc sheaf**: the functor of finite
projective `W(A)`-lattices in `W(A)[1/p]ⁿ` on perfect rings `A` with `p = 0` is a sheaf for the fpqc
topology on perfect affine schemes. -/
theorem isSheaf_perfectWittLatticeFunctor :
    Presieve.IsSheaf (perfectFpqcTopology.{u} p)
      (unopUnop _ ⋙ perfectWittLatticeFunctor p n) := by
  rw [isSheaf_perfectFpqcTopology_iff]
  intro A m B f hf
  rw [Presieve.isSheafFor_arrows_iff]
  intro Λ hΛ
  exact existsUnique_perfectWittLatticeFunctor_map_eq f hf Λ fun k l C g₁ g₂ hg ↦
    hΛ k l (op C) g₁.op g₂.op (congrArg Quiver.Hom.op hg)

end TauCeti.AffineGrassmannian
