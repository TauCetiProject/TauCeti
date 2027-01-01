/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.BoundedChain
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RankTwo.DyckChain
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Quotient

/-!
# The zero fibre of the minuscule convolution map in rank two

Let `k` be a commutative ring and `p` a prime. A point of the `2 n`-step minuscule convolution
Grassmannian of `GL₂` over a perfect `k`-algebra `S` of characteristic `p` is a chain of lattices
`Λ₀, Λ₁, …, Λ_{2n}` in `W(S)[1/p]²`, beginning with the standard lattice, such that `Λ_i` and
`Λ_{i+1}` are in relative position `(1, 0)` at every perfect field point. The convolution map sends
it to `Λ_{2n}`. Its *zero fibre* is the locus `Λ_{2n} = p ^ n Λ₀`, which is the fibre over the base
point of the affine Grassmannian of `PGL₂`.

For `h : ℕ → ℕ`, we define the locus of Dyck chains of shape `h`, by the equations
`Λ_j = p ^ ((j - i)/2) Λ_i` for the level chords `(i, j)` of `h`. We show that the zero fibre is the
union, on points over perfect fields, of these loci for the height functions of the Dyck words of
semilength `n`. Each of them is closed, and if `k` has characteristic `p` they are not contained in
each other. So there are `catalan n` of them: one for `n = 0` and `n = 1`, and two for
`n = 2`. Neither the loci nor their number depends on a ring of coefficients for sheaves.

## Main definitions

* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber`: the zero fibre.
* `TauCeti.AffineGrassmannian.wittDyckChains`: the locus of Dyck chains of a given shape.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittDyckChains_iff`: the equations of the locus of Dyck chains.
* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber_obj_eq_iUnion`: the decomposition of the zero
  fibre.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittDyckChains_iff` and
  `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittMinusculeZeroFiber_iff`: the loci are closed
  in the product of affine Grassmannians.
* `TauCeti.AffineGrassmannian.wittDyckChains_height_le_iff`: the loci of different Dyck words are
  not contained in each other.
* `TauCeti.AffineGrassmannian.card_range_wittDyckChains_height`: their number is `catalan n`.

## References

* M. Fontaine, J. Kamnitzer and G. Kuperberg, *Buildings, spiders, and geometric Satake*,
  Compos. Math. 149 (2013), for the fibres of convolution maps in equal characteristic.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), for convolution in the Witt vector affine Grassmannian.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.CommAlgCat

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ} {h : ℕ → ℕ} {d : ℕ}
  {S : PerfectFpAlgCat.{w} p k}

local notation "𝕎" => WittVector p

/-- The lattices of rank two over `W(A)`. -/
local notation "Lat(" A ")" => ProjectiveLattice (WittVector p A)
  (Localization.Away (p : WittVector p A)) (Fin 2 → Localization.Away (p : WittVector p A))

/-! ### The loci -/

variable (p k h d) in
/-- **The Dyck chains of shape `h`** in the Witt vector affine Grassmannian of `GL₂`: the chains
`Λ₀, …, Λ_d` of lattices such that `Λ₀` is the standard lattice, and which are Dyck chains of shape
`h` (`TauCeti.ProjectiveLattice.IsDyckChain`) at every perfect field point. By
`TauCeti.AffineGrassmannian.mem_wittDyckChains_iff` the equations `Λ_j = p ^ ((j - i)/2) Λ_i` for
the level chords `(i, j)` of `h` then hold over the perfect algebra itself. -/
noncomputable def wittDyckChains : Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) where
  obj S := {Λ | Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
    ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
      IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)}
  map {S T} f Λ hΛ := by
    refine ⟨?_, fun K _ _ _ φ ↦ ?_⟩
    · rw [FunctorToTypes.pi_map_apply, hΛ.1, perfectAlgebraWittLatticeFunctor_map_apply]
      exact awayNatCastBaseChange_standard _
    · simpa only [FunctorToTypes.pi_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
        ← awayNatCastBaseChange_comp, ← WittVector.map_comp] using
          hΛ.2 (φ.comp (f.hom.hom : S.obj →+* T.obj))

variable (p k n) in
/-- **The zero fibre of the minuscule convolution map** of `2 n` steps, for the Witt vector affine
Grassmannian of `GL₂`: the chains `Λ₀, …, Λ_{2n}` of lattices such that `Λ₀` is the standard
lattice, `Λ_i` and `Λ_{i+1}` are in relative position `(1, 0)` at every perfect field point, and
`Λ_{2n} = p ^ n Λ₀`. In the affine Grassmannian of `PGL₂`, the last condition says that `Λ_{2n}` is
the base point. -/
noncomputable def wittMinusculeZeroFiber : Subfunctor (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) where
  obj S := {Λ | Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
    (∀ i : Fin (2 * n), HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
    HasWittRelativePosition (fun _ ↦ (n : ℤ)) (Λ 0) (Λ (Fin.last _))}
  map {S T} f Λ hΛ := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, FunctorToTypes.pi_map_apply,
      perfectAlgebraWittLatticeFunctor_map_apply]
    refine ⟨?_, fun i ↦ (hΛ.2.1 i).awayNatCastBaseChange _, hΛ.2.2.awayNatCastBaseChange _⟩
    rw [hΛ.1]
    exact awayNatCastBaseChange_standard _

variable {Λ : Fin (d + 1) → ProjectiveLattice (WittVector p S.obj)
  (Localization.Away (p : WittVector p S.obj)) (Fin 2 → Localization.Away (p : WittVector p S.obj))}

/-- Unfolds `TauCeti.AffineGrassmannian.wittDyckChains`. -/
theorem mem_wittDyckChains : Λ ∈ (wittDyckChains p k h d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h
          fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ) :=
  Iff.rfl

/-- **Equations for the Dyck chains.** A chain `Λ₀, …, Λ_d` over a perfect algebra is a Dyck chain
of shape `h` exactly when `Λ₀` is the standard lattice, `Λ_i` and `Λ_{i+1}` are in relative position
`(1, 0)`, and `Λ_j = p ^ ((j - i)/2) Λ_i` for all level chords `(i, j)` of `h`. -/
theorem mem_wittDyckChains_iff : Λ ∈ (wittDyckChains p k h d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      (∀ i : Fin d, HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
      ∀ i j : Fin (d + 1), IsLevelChord h i j → Λ j =
        GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^
            (((j - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i := by
  have := S.property.perfectRing
  refine mem_wittDyckChains.trans (and_congr_right fun _ ↦ ⟨fun H ↦ ⟨fun i ↦
    hasWittRelativePosition_iff.2 fun K _ _ _ φ ↦ (H φ).step i, fun i j hij ↦ ?_⟩,
    fun H K _ _ _ φ ↦ ⟨fun i ↦ hasWittRelativePosition_iff.1 (H.1 i) φ, fun i j hij ↦ ?_⟩⟩)
  · refine (hasWittRelativePosition_const_iff S.property.natCast_eq_zero _).1
      (hasWittRelativePosition_iff.2 fun K _ _ _ φ ↦ ?_)
    exact hasWittRelativePosition_iff_hasRelativePosition.1
      ((hasWittRelativePosition_const_iff (CharP.cast_eq_zero K p) _).2 ((H φ).eq_smul i j hij))
  · rw [H.2 i j hij]
    exact awayNatCastBaseChange_scalar_smul _ _ _ _ _

/-- Over a perfect field, the points are the Dyck chains which begin with the standard lattice. -/
theorem mem_wittDyckChains_field_iff {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : Fin (d + 1) → Lat(K)} :
    Λ ∈ (wittDyckChains p k h d).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      Λ 0 = standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin 2) ∧
        IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h Λ := by
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  refine ⟨fun H ↦ ⟨H.1, ?_⟩, fun H ↦ mem_wittDyckChains_iff.2 ⟨H.1, fun i ↦
    hasWittRelativePosition_iff_hasRelativePosition.2 (H.2.step i), H.2.eq_smul⟩⟩
  simpa only [WittVector.map_id, awayNatCastBaseChange_id] using
    (mem_wittDyckChains.1 H).2 (RingHom.id K)

/-- The zero fibre consists of the chains with steps of type `(1, 0)` from the standard lattice
`Λ₀` to `p ^ n Λ₀`. -/
theorem mem_wittMinusculeZeroFiber {Λ : Fin (2 * n + 1) → Lat(S.obj)} :
    Λ ∈ (wittMinusculeZeroFiber p k n).obj S ↔
      Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
        (∀ i : Fin (2 * n), HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
        Λ (Fin.last _) = GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^ (n : ℤ)) • Λ 0 := by
  have := S.property.perfectRing
  rw [← hasWittRelativePosition_const_iff S.property.natCast_eq_zero]
  rfl

/-- The Dyck chains for the height function of a Dyck word of semilength `n` are contained in the
zero fibre. -/
theorem wittDyckChains_height_le {q : DyckWord} (hq : q.semilength = n) :
    wittDyckChains.{w} p k q.height (2 * n) ≤ wittMinusculeZeroFiber p k n := by
  intro S Λ hΛ
  obtain ⟨h0, hstep, hchord⟩ := mem_wittDyckChains_iff.1 hΛ
  have hq' := hq ▸ q.isDyckHeight_height
  refine mem_wittMinusculeZeroFiber.2 ⟨h0, hstep, (hchord 0 (Fin.last _) ⟨Nat.zero_le _, ?_,
    fun l _ ↦ hq'.zero.trans_le (Nat.zero_le _)⟩).trans (by simp)⟩
  exact hq'.zero.trans (q.height_eq_zero (by simp [hq])).symm

/-- **Decomposition of the zero fibre.** Over a perfect field, the points of the zero fibre of the
minuscule convolution map of `2 n` steps are the union of the Dyck chains for the Dyck words of
semilength `n`. -/
theorem wittMinusculeZeroFiber_obj_eq_iUnion (hS : IsField S.obj) :
    (wittMinusculeZeroFiber p k n).obj S =
      ⋃ q : {q : DyckWord // q.semilength = n},
        (wittDyckChains p k q.val.height (2 * n)).obj S := by
  refine Set.Subset.antisymm (fun Λ hΛ ↦ ?_)
    (Set.iUnion_subset fun q ↦ wittDyckChains_height_le q.property S)
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hS
  obtain ⟨h0, hstep, hl⟩ := mem_wittMinusculeZeroFiber.1 hΛ
  obtain ⟨q, hq, hΛ⟩ := exists_dyckWord_isDyckChain (WittVector.irreducible p)
    (fun i ↦ hasWittRelativePosition_iff_hasRelativePosition.1 (hstep i)) hl
  exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, mem_wittDyckChains_field_iff.2 ⟨h0, hΛ⟩⟩

/-! ### Closedness -/

/-- The condition that a lattice is the standard lattice is closed. -/
private theorem exists_ideal_map_eq_standard_iff
    (Λ : (perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (perfectAlgebraWittLatticeFunctor p 2 k).map f Λ =
          standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin 2) ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I, hI⟩ := exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff Λ
    (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2))
  refine ⟨I, fun {T} f ↦ ?_⟩
  rw [← hI, perfectAlgebraWittLatticeFunctor_map_apply f (standard _ _ _),
    awayNatCastBaseChange_standard]

/-- The condition that two lattices agree up to a given power of `p` is closed. -/
private theorem exists_ideal_map_eq_scalar_smul_iff (m : ℤ) (Λ Λ' : Lat(S.obj)) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      Λ'.awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)) =
          GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (p : 𝕎 T.obj)) (p : 𝕎 T.obj)).unit ^ m) •
              Λ.awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj)) ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I, hI⟩ := exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff (k := k) Λ'
    (GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^ m) • Λ)
  refine ⟨I, fun {T} f ↦ ?_⟩
  rw [← hI, perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
    awayNatCastBaseChange_scalar_smul]

/-- The chains with steps of type `(1, 0)` are the chains with steps bounded by `(1, 0)`. -/
private theorem forall_hasWittRelativePosition_single_iff {Λ : Fin (d + 1) → Lat(S.obj)} :
    (∀ i : Fin d, HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ↔
      Λ ∈ (wittBoundedChains k fun _ : Fin d ↦ (Pi.single 0 1 : Fin 2 → ℤ)).obj S :=
  (forall_congr' fun _ ↦ (hasWittRelativePositionLE_iff_of_forall_eq_or_eq (m := 0)
    (by simp [Fin.forall_fin_two])).symm).trans mem_wittBoundedChains.symm

/-- **The Dyck chains of shape `h` are closed** in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittDyckChains_iff (h : ℕ → ℕ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈
          (wittDyckChains p k h d).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I₀, h₀⟩ := exists_ideal_map_eq_standard_iff (Λ 0)
  obtain ⟨I₁, h₁⟩ := exists_ideal_map_mem_wittBoundedChains_iff (fun _ ↦ Pi.single 0 1) Λ
  choose I₂ h₂ using fun x : {x : Fin (d + 1) × Fin (d + 1) // IsLevelChord h x.1 x.2} ↦
    exists_ideal_map_eq_scalar_smul_iff ((x.val.2 - x.val.1 : ℕ) / 2 : ℕ) (Λ x.val.1) (Λ x.val.2)
  refine ⟨I₀ ⊔ (I₁ ⊔ ⨆ x, I₂ x), fun {T} f ↦ ?_⟩
  rw [sup_le_iff, sup_le_iff, iSup_le_iff]
  refine mem_wittDyckChains_iff.trans (and_congr (h₀ f) (and_congr
    (forall_hasWittRelativePosition_single_iff.trans (h₁ f)) ?_))
  simp only [← h₂, Subtype.forall, Prod.forall, FunctorToTypes.pi_map_apply,
    perfectAlgebraWittLatticeFunctor_map_apply]

/-- **The zero fibre of the minuscule convolution map is closed** in the product of affine
Grassmannians. -/
theorem exists_ideal_map_mem_wittMinusculeZeroFiber_iff
    (Λ : (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
          perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈ (wittMinusculeZeroFiber p k n).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I₀, h₀⟩ := exists_ideal_map_eq_standard_iff (Λ 0)
  obtain ⟨I₁, h₁⟩ := exists_ideal_map_mem_wittBoundedChains_iff (fun _ ↦ Pi.single 0 1) Λ
  obtain ⟨I₂, h₂⟩ := exists_ideal_map_eq_scalar_smul_iff n (Λ 0) (Λ (Fin.last _))
  refine ⟨I₀ ⊔ (I₁ ⊔ I₂), fun {T} f ↦ ?_⟩
  rw [sup_le_iff, sup_le_iff]
  exact mem_wittMinusculeZeroFiber.trans (and_congr (h₀ f) (and_congr
    (forall_hasWittRelativePosition_single_iff.trans (h₁ f)) (h₂ f)))

/-! ### The loci of different Dyck words -/

section Distinct

variable {k : Type u} [CommRing k] [CharP k p]

/-- **The loci of different Dyck words are not contained in each other.** -/
theorem wittDyckChains_height_le_iff {q q' : DyckWord} (hq : q.semilength = n)
    (hq' : q'.semilength = n) : wittDyckChains.{u} p k q.height (2 * n) ≤
      wittDyckChains p k q'.height (2 * n) ↔ q = q' := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  -- Take a free chain over an algebraic closure `K` of a residue field of `k`.
  have := CharP.nontrivial_of_char_ne_one (R := k) (Fact.out : p.Prime).ne_one
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (k ⧸ m)
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap k K), CharP.cast_eq_zero, map_zero])
  have hK : CommAlgCat.isPerfectFpAlgebra p (.of k K) :=
    CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero K p⟩
  have : Infinite (𝕎 K ⧸ Ideal.span {(p : 𝕎 K)}) := .of_injective _
    (WittVector.quotientPEquivOfNatCastEqZero (CharP.cast_eq_zero K p)).symm.injective
  have hqh := hq ▸ q.isDyckHeight_height
  have hqh' := hq' ▸ q'.isDyckHeight_height
  obtain ⟨Λ, h0, hΛ, hfree⟩ := exists_isDyckChain_forall_isLevelChord
    (hξ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K))
    (fun Λ ↦ by
      obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) Λ
      exact infinite_setOf_hasRelativePosition_single g) hqh
    (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin 2))
  have hΛ' := (mem_wittDyckChains_field_iff.1
    (hle ⟨.of k K, hK⟩ (mem_wittDyckChains_field_iff.2 ⟨h0, hΛ⟩))).2
  -- Its equations are those for the chords of `q`, so the chords of `q'` are chords of `q`.
  refine DyckWord.eq_of_isLevelChord_imp hq hq' fun i j hj hij ↦ ?_
  let i' : Fin (2 * n + 1) := ⟨i, Nat.lt_succ_of_le (hij.le.trans hj)⟩
  let j' : Fin (2 * n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact hfree i' j' hij.le (hqh'.even_sub hij hj) (hΛ'.eq_smul i' j' hij)

variable (p k n) in
/-- The zero fibre of the minuscule convolution map of `2 n` steps is the union of `catalan n`
different loci of Dyck chains. -/
theorem card_range_wittDyckChains_height :
    Nat.card (Set.range fun q : {q : DyckWord // q.semilength = n} ↦
      wittDyckChains.{u} p k q.val.height (2 * n)) = catalan n := by
  have hinj : Function.Injective fun q : {q : DyckWord // q.semilength = n} ↦
      wittDyckChains.{u} p k q.val.height (2 * n) := fun q q' h ↦
    Subtype.ext ((wittDyckChains_height_le_iff q.property q'.property).1 h.le)
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]

end Distinct

end TauCeti.AffineGrassmannian
