/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.Sites.Perfect
public import TauCeti.RingTheory.Perfect.TensorProduct
public import TauCeti.RingTheory.WittVector.Units
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.Module.ProjectiveLattice.Descent
import TauCeti.Algebra.Module.ProjectiveLattice.Pi
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Pi
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.CategoryTheory.Subfunctor.Basic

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
modulo `p` (`WittVector.bijective_quotSMulTop_map_productMap`). These are the inputs of the descent
theorem for lattices along algebras which are faithfully flat modulo an element
(`TauCeti.ProjectiveLattice.existsUnique_awayNatCastBaseChange_eq`).

Base change of lattices is moreover injective along every injective map of perfect rings with
`p = 0`, flat or not. In particular, a lattice is determined by its pullback along any map of
perfect affine schemes for which the ring map is injective.

## Main declarations

* `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor_map_injective`: base change along an
  injective map of perfect rings is injective on lattices.
* `TauCeti.AffineGrassmannian.existsUnique_forall_awayNatCastBaseChange_map_eq`: for perfect rings
  `R → Bₖ` with `R → ∏ Bₖ` faithfully flat, lattices over the `W(Bₖ)` whose pullbacks to the
  `W(Bₖ ⊗[R] Bₗ)` agree come from a unique lattice over `W(R)`.
* `TauCeti.AffineGrassmannian.existsUnique_perfectWittLatticeFunctor_map_eq`: the same descent, for
  the values of the functor `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor`.
* `TauCeti.AffineGrassmannian.isSheaf_perfectWittLatticeFunctor`: the functor is an fpqc sheaf.
* `TauCeti.AffineGrassmannian.map_mem_determinantWittLatticeSubfunctor_iff`,
  `TauCeti.AffineGrassmannian.isSheaf_determinantWittLatticeSubfunctor`: base change along an
  injective map reflects the property to have determinant `p ^ N`, and the lattices of determinant
  `p ^ N` form an fpqc sheaf.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §4 and §8. They prove descent of vector bundles for the finer v-topology.
-/

public section

open CategoryTheory Opposite TensorProduct
open scoped WittVector

namespace TauCeti.AffineGrassmannian

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Base change along `W(A) → W(B) → W(C)` is base change along `W(A) → W(C)`. -/
private theorem awayNatCastBaseChange_map_comp {ι : Type*} [Finite ι] {A B C : Type*} [CommRing A]
    [CommRing B] [CommRing C]
    [FaithfulSMul (WittVector p B) (Localization.Away (p : WittVector p B))]
    [FaithfulSMul (WittVector p C) (Localization.Away (p : WittVector p C))] (f : A →+* B)
    (g : B →+* C) (Λ : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
      (ι → Localization.Away (p : WittVector p A))) :
    (Λ.awayNatCastBaseChange (WittVector.map f)).awayNatCastBaseChange (WittVector.map g) =
      Λ.awayNatCastBaseChange (WittVector.map (g.comp f)) := by
  rw [WittVector.map_comp, ProjectiveLattice.awayNatCastBaseChange_comp]

section Ring

variable {ι : Type*} [Finite ι] {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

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
  let := WittVector.mapAlgebra p R S
  let := WittVector.mapAlgebra p R (S ⊗[R] S)
  have hS := RingHom.congr_fun (WittVector.algebraMap_mapAlgebra (p := p) (R := R) (S := S))
  let i₁ : WittVector p S →ₐ[WittVector p R] WittVector p (S ⊗[R] S) :=
    { WittVector.map (algebraMap S (S ⊗[R] S)) with
      commutes' r := (RingHom.congr_fun (WittVector.map_comp _ _) r).symm }
  let i₂ : WittVector p S →ₐ[WittVector p R] WittVector p (S ⊗[R] S) :=
    { WittVector.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).toRingHom with
      commutes' r := (RingHom.congr_fun (WittVector.map_comp _ _) r).symm.trans <|
        congrArg (WittVector.map · r) (Algebra.TensorProduct.includeRight.comp_algebraMap) }
  have hfrobR := surjective_frobenius R p
  have hfrobS := surjective_frobenius S p
  have := WittVector.faithfullyFlat_quotient_span_natCast p (R := R) (A := S) hS
    hfrobS hfrobR
  exact ProjectiveLattice.existsUnique_awayNatCastBaseChange_eq (i₁ := i₁) (i₂ := i₂)
    (WittVector.bijective_quotSMulTop_map_productMap p hS hS hfrobS hfrobS
      (fun _ ↦ rfl) (fun _ ↦ rfl)) Λ h

end Ring

section Family

variable {ι : Type*} [Finite ι] {R : Type*} [CommRing R] {κ : Type*} [Finite κ] {B : κ → Type*}
  [∀ k, CommRing (B k)] [∀ k, Algebra R (B k)]

/-- Let `Λ` be a lattice over `W(∏ Bₖ)` with components `Λ k` over `W(Bₖ)`. The two pullbacks of
`Λ` to `W((∏ Bₖ) ⊗ (∏ Bₖ))` agree if those of `Λ k` and `Λ l` to `W(Bₖ ⊗ Bₗ)` do. -/
private theorem awayNatCastBaseChange_includeLeft_eq_includeRight
    [∀ k, FaithfulSMul (WittVector p (B k)) (Localization.Away (p : WittVector p (B k)))]
    [∀ k l, FaithfulSMul (WittVector p (B k ⊗[R] B l))
      (Localization.Away (p : WittVector p (B k ⊗[R] B l)))]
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
  have hkl := h k l
  rw [awayNatCastBaseChange_map_comp, awayNatCastBaseChange_map_comp] at hkl
  rw [awayNatCastBaseChange_map_comp, awayNatCastBaseChange_map_comp, e₁, e₂, hkl]

/-- **Descent of Witt vector lattices along a finite family.** Let `R → Bₖ` be finitely many maps of
perfect rings with `R → ∏ Bₖ` faithfully flat, where `R` has characteristic `p`. A family of
lattices over the `W(Bₖ)` whose base changes to the `W(Bₖ ⊗[R] Bₗ)` agree comes from a unique
lattice over `W(R)`. -/
theorem existsUnique_forall_awayNatCastBaseChange_map_eq [CharP R p] [PerfectRing R p]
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
  obtain ⟨Λ', hΛ', hunique⟩ := ProjectiveLattice.existsUnique_forall_awayNatCastBaseChange_eq
    (WittVector.bijective_pi_map (p := p) (f := Pi.evalRingHom B) Function.bijective_id) Λ
  obtain ⟨Λ₀, hΛ₀, hunique₀⟩ := existsUnique_awayNatCastBaseChange_map_eq (R := R) Λ'
    (awayNatCastBaseChange_includeLeft_eq_includeRight fun k l ↦ by rw [hΛ', hΛ', h])
  have hcomp (M : ProjectiveLattice (WittVector p R) (Localization.Away (p : WittVector p R))
      (ι → Localization.Away (p : WittVector p R))) (k : κ) :
      M.awayNatCastBaseChange (WittVector.map (algebraMap R (B k))) =
        (M.awayNatCastBaseChange (WittVector.map (algebraMap R (∀ k, B k)))).awayNatCastBaseChange
          (WittVector.map (Pi.evalRingHom B k)) := by
    rw [awayNatCastBaseChange_map_comp]
    exact congrArg (fun f ↦ M.awayNatCastBaseChange (WittVector.map f)) (RingHom.ext fun _ ↦ rfl)
  exact ⟨Λ₀, fun k ↦ by rw [hcomp, hΛ₀, hΛ'],
    fun M hM ↦ hunique₀ _ (hunique _ fun k ↦ by rw [← hcomp, hM])⟩

end Family

/-- Base change of Witt vector lattices along an injective map of perfect rings is injective: a
lattice over `W(A)` is determined by its base change to `W(B)`. -/
theorem perfectWittLatticeFunctor_map_injective {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (f : A ⟶ B) (hf : Function.Injective f.hom.hom) :
    Function.Injective ((perfectWittLatticeFunctor p n).map f) := by
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp A.property
  intro Λ Λ' h
  rw [perfectWittLatticeFunctor_map_apply, perfectWittLatticeFunctor_map_apply] at h
  exact ProjectiveLattice.awayNatCastBaseChange_injective (WittVector.map f.hom.hom)
    (fun _ ↦ (WittVector.natCast_dvd_map_iff hA0 hf).mp) h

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
    exact ⟨default, fun k ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  have : Module.FaithfullyFlat A.obj (∀ k, (B k).obj) := (faithfullyFlat_pi_iff_module _).mp hf
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA0
  have (k : κ) : PerfectRing (B k).obj p := (isPerfectFpAlgebra_iff.mp (B k).property).1
  -- The rings `B k ⊗[A] B l` are perfect, so the hypothesis applies to them.
  let C (k l : κ) : (isPerfectFpAlgebra.{u} p).FullSubcategory :=
    ⟨.of ((B k).obj ⊗[A.obj] (B l).obj),
      isPerfectFpAlgebra.tensorProduct A.property (B k).property (B l).property⟩
  simp only [perfectWittLatticeFunctor_map_apply] at h ⊢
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

/-- **Having determinant `p ^ N` is reflected along injective maps** of perfect rings. -/
theorem map_mem_determinantWittLatticeSubfunctor_iff {N : ℕ}
    {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B)
    (hf : Function.Injective f.hom.hom) {Λ : (perfectWittLatticeFunctor p n).obj A} :
    (perfectWittLatticeFunctor p n).map f Λ ∈ (determinantWittLatticeSubfunctor p n N).obj B ↔
      Λ ∈ (determinantWittLatticeSubfunctor p n N).obj A := by
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp A.property
  rw [perfectWittLatticeFunctor_map_apply, mem_determinantWittLatticeSubfunctor,
    mem_determinantWittLatticeSubfunctor]
  exact ProjectiveLattice.hasDeterminant_natCast_pow_awayNatCastBaseChange_iff
    (WittVector.map f.hom.hom) fun _ ↦ (WittVector.natCast_dvd_map_iff hA0 hf).mp

variable (p n) in
/-- **The lattices of determinant `p ^ N` form an fpqc sheaf** on perfect affine schemes: a lattice
over `W(A)` has determinant `p ^ N` as soon as this holds locally on `A`. -/
theorem isSheaf_determinantWittLatticeSubfunctor (N : ℕ) :
    Presieve.IsSheaf (perfectFpqcTopology.{u} p)
      (unopUnop _ ⋙ (determinantWittLatticeSubfunctor p n N).toFunctor) := by
  refine Presieve.isSheaf_iso _ (Subfunctor.whiskerLeftToFunctorIso _ _).symm ?_
  rw [Subfunctor.isSheaf_iff _ (isSheaf_perfectWittLatticeFunctor p n)]
  rintro ⟨⟨A⟩⟩ Λ hΛ
  obtain ⟨m, B, f, hf, hB⟩ := mem_perfectFpqcTopology_iff.mp hΛ
  -- The product `P` of the `B i` is perfect, `A → P` is injective and `W(P)` is the product of the
  -- `W(B i)`.
  have hBp (i : Fin m) := isPerfectFpAlgebra_iff.mp (B i).property
  have (i : Fin m) : PerfectRing (B i).obj p := (hBp i).1
  let P : (isPerfectFpAlgebra.{u} p).FullSubcategory := ⟨.of (∀ i, (B i).obj),
    isPerfectFpAlgebra_iff.mpr ⟨⟨Function.Bijective.piMap fun i ↦ PerfectRing.bijective_frobenius⟩,
      funext fun i ↦ (hBp i).2⟩⟩
  let g : A ⟶ P := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.pi fun i ↦ (f i).hom.hom))
  rw [Subfunctor.mem_whiskerLeft_obj_iff]
  refine (map_mem_determinantWittLatticeSubfunctor_iff g hf.injective).mp ?_
  rw [perfectWittLatticeFunctor_map_apply, mem_determinantWittLatticeSubfunctor,
    ProjectiveLattice.hasDeterminant_iff_forall_awayNatCastBaseChange
      (WittVector.bijective_pi_map (p := p) (f := Pi.evalRingHom fun i ↦ (B i).obj)
        Function.bijective_id)]
  intro i
  -- The component of `W(g)` at `i` is `W(f i)`, and the map of `unopUnop _ ⋙ F` along the opposite
  -- of `f i` is by definition the map of `F` along `f i`.
  have hg : (Pi.evalRingHom (fun i ↦ (B i).obj) i).comp g.hom.hom = (f i).hom.hom :=
    RingHom.ext fun _ ↦ rfl
  have hi : (perfectWittLatticeFunctor p n).map (f i) Λ ∈
      (determinantWittLatticeSubfunctor p n N).obj (B i) :=
    (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mp (hB i)
  rw [perfectWittLatticeFunctor_map_apply, mem_determinantWittLatticeSubfunctor] at hi
  rwa [awayNatCastBaseChange_map_comp, hg, map_pow, map_natCast]

end TauCeti.AffineGrassmannian
