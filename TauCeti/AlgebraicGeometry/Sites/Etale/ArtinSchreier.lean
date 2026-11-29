/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.EpiMono

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Abelian
import TauCeti.AlgebraicGeometry.Sites.Small
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

/-!
# The Artin–Schreier sequence

In characteristic `p`, adjoining a root of `X^p - X - a` gives an étale cover on which
`a` is the difference between a Frobenius power and its base. A Frobenius-fixed section
agrees with a prime-field element in the local ring at each point, hence also on an open
neighbourhood. This identifies the kernel with the constant sheaf of prime-field elements.

## Main declarations

* AlgebraicGeometry.Scheme.artinSchreierHom: Frobenius minus identity on the small étale site.
* AlgebraicGeometry.Scheme.artinSchreierConstantIsoKernel: the kernel comparison with constants.
* AlgebraicGeometry.Scheme.artinSchreier_sequence: short exactness on the small étale site.

## References

* [Stacks Project, Section 59.63](https://stacks.math.columbia.edu/tag/0A3J)
-/

public section

open CategoryTheory Limits Polynomial Opposite

namespace AlgebraicGeometry.Scheme

universe u

/-- The affine root cover for an Artin–Schreier equation. -/
theorem exists_etale_specMap_artinSchreier_root (R : CommRingCat.{u}) (p : ℕ)
    (hchar : (p : R) = 0) (a : R) :
    ∃ (B : CommRingCat.{u}) (f : R ⟶ B), Etale (Spec.map f) ∧ Surjective (Spec.map f) ∧
      ∃ b : B, b ^ p - b = f a := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨R, 𝟙 R, by rw [Spec.map_id]; infer_instance, by rw [Spec.map_id]; infer_instance,
      0, Subsingleton.elim _ _⟩
  by_cases hp0 : p = 0
  · subst p
    exact ⟨R, 𝟙 R, by rw [Spec.map_id]; infer_instance, by rw [Spec.map_id]; infer_instance,
      1 - a, by simp⟩
  have hp : 1 < p := by
    by_contra! h
    obtain rfl : p = 1 := by omega
    simp at hchar
  let q : R[X] := X ^ p - X - C a
  -- The perturbation of the leading term has degree at most one.
  have hlt : (X + C a : R[X]).degree < p := by
    refine (degree_add_le _ _).trans_lt ?_
    rw [degree_X, max_lt_iff]
    exact ⟨WithBot.coe_lt_coe.mpr hp,
      degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hp))⟩
  have hq : q = X ^ p - (X + C a) := by dsimp [q]; abel
  have hmonic : q.Monic := hq ▸ monic_X_pow_sub hlt
  have hderiv : q.derivative = -1 := by
    simp [q, derivative_sub, derivative_X_pow, hchar]
  have hsep : q.Separable := by
    rw [separable_def', hderiv]
    exact ⟨0, -1, by simp⟩
  let B := CommRingCat.of (AdjoinRoot q)
  let f : R ⟶ B := CommRingCat.ofHom (algebraMap R B)
  have hdeg : q.natDegree = p := by
    have hne : (X + C a : R[X]) ≠ 0 := fun h ↦
      (one_ne_zero (α := R)) (by simpa using congrArg (fun f : R[X] ↦ f.coeff 1) h)
    have hlt' : (X + C a : R[X]).natDegree < p := (natDegree_lt_iff_degree_lt hne).2 hlt
    rw [hq, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [natDegree_X_pow] using hlt'
  -- A monic polynomial of positive degree gives a free algebra of positive rank.
  have : Module.Free R (AdjoinRoot q) := hmonic.free_adjoinRoot
  have : Nontrivial (AdjoinRoot q) :=
    Module.nontrivial_of_finrank_pos (by
      rw [(AdjoinRoot.powerBasis' hmonic).finrank, AdjoinRoot.powerBasis'_dim, hdeg]
      exact Nat.zero_lt_of_lt hp)
  have : Algebra.IsStandardEtale R (AdjoinRoot q) := hmonic.isStandardEtale_adjoinRoot hsep
  have heta : Etale (Spec.map f) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have hsurj : Surjective (Spec.map f) := ((flat_and_surjective_SpecMap_iff f).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)).2
  have hroot := (AdjoinRoot.aeval_eq (f := q) q).trans AdjoinRoot.mk_self
  refine ⟨B, f, heta, hsurj, AdjoinRoot.root q, ?_⟩
  change AdjoinRoot.root q ^ p - AdjoinRoot.root q = AdjoinRoot.of q a
  exact sub_eq_zero.mp (by simpa [q] using hroot)

/-- In characteristic `p`, any global section is `b ^ p - b` on an étale cover. -/
theorem exists_etale_cover_artinSchreier_root {X : Scheme.{u}} {p : ℕ}
    (hchar : (p : Γ(X, ⊤)) = 0) (a : Γ(X, ⊤)) :
    ∃ 𝒰 : Cover.{u} (precoverage @Etale) X,
      ∀ i, ∃ b : Γ(𝒰.X i, ⊤), b ^ p - b = (𝒰.f i).appTop a := by
  let 𝒱 := X.affineOpenCover
  let φ (i : 𝒱.I₀) : Γ(X, ⊤) ⟶ 𝒱.X i := (𝒱.f i).appTop ≫ (ΓSpecIso (𝒱.X i)).hom
  have hchar' (i : 𝒱.I₀) : (p : 𝒱.X i) = 0 := by
    simpa using congrArg (φ i) hchar
  choose B f het hsur b hb using
    fun i ↦ exists_etale_specMap_artinSchreier_root (𝒱.X i) p (hchar' i) (φ i a)
  let (i : 𝒱.I₀) : Etale (Spec.map (f i)) := het i
  let 𝒰 : Cover.{u} (precoverage @Etale) X :=
    Cover.mkOfCovers 𝒱.I₀ (fun i ↦ Spec (B i)) (fun i ↦ Spec.map (f i) ≫ 𝒱.f i)
      (fun x ↦ by
        obtain ⟨i, y, rfl⟩ := 𝒱.openCover.exists_eq x
        have := hsur i
        obtain ⟨z, rfl⟩ := (Spec.map (f i)).surjective y
        exact ⟨i, z, rfl⟩)
      fun _ ↦ inferInstance
  refine ⟨𝒰, fun (i : 𝒱.I₀) ↦ ⟨(ΓSpecIso (B i)).inv (b i), ?_⟩⟩
  change (ΓSpecIso (B i)).inv (b i) ^ p - (ΓSpecIso (B i)).inv (b i) =
    (Spec.map (f i) ≫ 𝒱.f i).appTop a
  simp only [← map_pow, ← map_sub, hb, Hom.comp_appTop, φ]
  rw [← CommRingCat.comp_apply, ΓSpecIso_inv_naturality]
  simp

variable (S : Scheme.{u})

/-- The additive group of the structure sheaf on the small étale site. -/
noncomputable abbrev GaEtale : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj (Ga S)

/-- The difference between Frobenius and the identity on the small étale site. -/
noncomputable def artinSchreierHom (p : ℕ) [Fact p.Prime] (hchar : (p : Γ(S, ⊤)) = 0) :
    GaEtale S ⟶ GaEtale S where
  hom :=
    { app U := AddCommGrpCat.ofHom
        { toFun := fun b : Γ(U.unop.left, ⊤) ↦ b ^ p - b
          map_zero' := by
            change (0 : Γ(U.unop.left, ⊤)) ^ p - 0 = 0
            rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
          map_add' := fun x y ↦ by
            let x' : Γ(U.unop.left, ⊤) := x
            let y' : Γ(U.unop.left, ⊤) := y
            change (x' + y') ^ p - (x' + y') = x' ^ p - x' + (y' ^ p - y')
            rcases subsingleton_or_nontrivial Γ(U.unop.left, ⊤) with h | h
            · exact Subsingleton.elim _ _
            · have : CharP Γ(U.unop.left, ⊤) p :=
                (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
                  (by simpa using congrArg U.unop.hom.appTop hchar)
              rw [add_pow_char]
              abel }
      naturality U _ f := by
        ext x
        let x' : Γ(U.unop.left, ⊤) := x
        let g := f.unop.left.appTop
        change g x' ^ p - g x' = g (x' ^ p - x')
        rw [map_sub, map_pow] }

/-- On sections, the Artin–Schreier map is `b ↦ b ^ p - b`. -/
@[simp]
lemma artinSchreierHom_app_apply (p : ℕ) [Fact p.Prime] (hchar : (p : Γ(S, ⊤)) = 0)
    (U : S.Etale) (b : Γ(U.left, ⊤)) :
    (artinSchreierHom S p hchar).hom.app (op U) b = b ^ p - b :=
  (rfl)

/-- The Artin–Schreier map is locally surjective on the small étale site. -/
theorem isLocallySurjective_artinSchreierHom (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) :
    Sheaf.IsLocallySurjective (artinSchreierHom S p hchar) where
  imageSieve_mem {U} a := by
    have hU : (p : Γ(U.left, ⊤)) = 0 := by simpa using congrArg U.hom.appTop hchar
    obtain ⟨𝒰, h𝒰⟩ := exists_etale_cover_artinSchreier_root hU a
    let f (i : 𝒰.I₀) : Etale.mk (𝒰.f i ≫ U.hom) ⟶ U :=
      MorphismProperty.Over.homMk (𝒰.f i)
    refine (smallEtaleTopology S).superset_covering ?_
      ((ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
      intro i
      obtain ⟨b, hb⟩ := h𝒰 i
      exact ⟨b, (artinSchreierHom_app_apply S p hchar (Etale.mk (𝒰.f i ≫ U.hom)) b).trans hb⟩
    · exact Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨i, y, rfl⟩ := (ofArrows_mem_precoverage_iff _).1 𝒰.mem₀ |>.1 x
        exact Set.mem_iUnion.2 ⟨i, y, rfl⟩

/-- The Artin–Schreier map is an epimorphism of sheaves on the small étale site. -/
theorem epi_artinSchreierHom (p : ℕ) [Fact p.Prime] (hchar : (p : Γ(S, ⊤)) = 0) :
    Epi (artinSchreierHom S p hchar) :=
  have := isLocallySurjective_artinSchreierHom S p hchar
  inferInstance

section

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [IsLocalRing R]

private lemma artinSchreier_root_field {K : Type*} [Field K] (f : ZMod p →+* K) (r : K)
    (hr : r ^ p = r) :
    ∃ c : ZMod p, f c = r := by
  have hs : (X ^ p - X : (ZMod p)[X]).Splits := by
    simpa [ZMod.card] using FiniteField.splits_X_pow_card_sub_X p (K := ZMod p)
  have hne : (X ^ p - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero (Fact.out : p.Prime).one_lt
  have hmem : r ∈ (Polynomial.map f (X ^ p - X)).roots := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, mem_roots hne]
    simp [IsRoot, hr]
  rw [hs.roots_map f] at hmem
  exact (Multiset.mem_map.mp hmem).imp fun _ h ↦ h.2

private lemma artinSchreier_root_local (f : ZMod p →+* R) (r : R) (hr : r ^ p = r) :
    ∃ c : ZMod p, f c = r := by
  let g := IsLocalRing.residue R
  obtain ⟨c, hc⟩ := artinSchreier_root_field (g.comp f) (g r) (by rw [← map_pow, hr])
  let d := r - f c
  have hc' : g (f c) = g r := hc
  have hg : g d = 0 := by simp [d, hc']
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    (by simpa only [map_natCast, map_zero] using congrArg f (ZMod.natCast_self p))
  have hd : d ^ p = d := by
    rw [show d = r - f c from rfl, sub_pow_char, hr, ← map_pow, ZMod.pow_card]
  -- The difference is in the maximal ideal and is killed by a unit.
  let e := d ^ (p - 1)
  have he : g e = 0 := by
    rw [show e = d ^ (p - 1) from rfl, map_pow, hg, zero_pow]
    exact Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have hu : IsUnit (1 - e) := by
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    intro h
    exact (h.map g).ne_zero he
  have hmul : d * (1 - e) = 0 := by
    rw [mul_sub, mul_one, show d * e = d ^ p by
      rw [show e = d ^ (p - 1) from rfl, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos],
      hd, sub_self]
  have : d = 0 := hu.mul_right_cancel (hmul.trans (zero_mul _).symm)
  exact ⟨c, (sub_eq_zero.mp this).symm⟩

end


private noncomputable def artinSchreierCast (p : ℕ) {R : Type*} [CommRing R]
    (h : (p : R) = 0) : ZMod p →+* R :=
  ZMod.castHom (ringChar.dvd h) R

private lemma artinSchreierCast_naturality (p : ℕ) {R B : Type*} [CommRing R] [CommRing B]
    (hR : (p : R) = 0) (f : R →+* B) (c : ZMod p) :
    f (artinSchreierCast p hR c) = ZMod.cast c := by
  have hB : (p : B) = 0 := by simpa only [map_natCast, map_zero] using congrArg f hR
  rw [← ZMod.castHom_apply (h := ringChar.dvd hB)]
  exact DFunLike.congr_fun (Subsingleton.elim (f.comp (artinSchreierCast p hR)) _) c

private lemma characteristic_of_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) {p : ℕ}
    (h : (p : Γ(Y, ⊤)) = 0) : (p : Γ(X, ⊤)) = 0 := by
  simpa using congrArg f.appTop h

private noncomputable def artinSchreierConstants (p : ℕ) : (S.Etaleᵒᵖ) ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{u} (ZMod p)))

private noncomputable def artinSchreierConstToGa (p : ℕ) (hchar : (p : Γ(S, ⊤)) = 0) :
    artinSchreierConstants S p ⟶ (GaEtale S).obj where
  app U := AddCommGrpCat.ofHom
    ((artinSchreierCast p (characteristic_of_appTop U.unop.hom hchar)).toAddMonoidHom.comp
      AddEquiv.ulift.toAddMonoidHom)
  naturality U V f := by
    ext c
    exact (artinSchreierCast_naturality p (characteristic_of_appTop U.unop.hom hchar)
      f.unop.left.appTop.hom c.down).symm

private theorem artinSchreierConstToGa_comp (p : ℕ) [Fact p.Prime] (hchar : (p : Γ(S, ⊤)) = 0) :
    artinSchreierConstToGa S p hchar ≫ (artinSchreierHom S p hchar).hom = 0 := by
  ext U c
  let f := artinSchreierCast p (characteristic_of_appTop U.unop.hom hchar)
  change f c.down ^ p - f c.down = 0
  rw [← map_pow, ZMod.pow_card, sub_self]

private lemma exists_open_artinSchreier_const {X : Scheme.{u}} (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (a : Γ(X, ⊤)) (ha : a ^ p = a) (x : X) :
    ∃ (V : X.Opens), x ∈ V ∧ ∃ c : ZMod p,
      V.ι.appTop a = artinSchreierCast p (characteristic_of_appTop V.ι hX) c := by
  let g := (X.presheaf.germ ⊤ x (by simp)).hom
  obtain ⟨c, hc⟩ := artinSchreier_root_local (g.comp (artinSchreierCast p hX)) (g a)
    (by rw [← map_pow, ha])
  obtain ⟨V, hx, j, k, h⟩ := X.presheaf.germ_eq x (by simp) (by simp)
    a (artinSchreierCast p hX c) hc.symm
  have hj : j = k := Subsingleton.elim _ _
  subst k
  let W : X.Opens := V
  refine ⟨W, hx, c, ?_⟩
  have he : W.ι.appTop = X.presheaf.map j.op ≫ W.topIso.inv := by
    rw [Opens.ι_appTop]
    change X.presheaf.map _ = X.presheaf.map j.op ≫
      X.presheaf.map ((eqToIso W.ι_image_top.symm).op).inv
    rw [← Functor.map_comp]
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  have hw : W.ι.appTop a = W.ι.appTop (artinSchreierCast p hX c) := by
    rw [he]
    exact congrArg W.topIso.inv h
  exact hw.trans (artinSchreierCast_naturality p hX W.ι.appTop.hom c)

private noncomputable def artinSchreierKernelFork (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) : KernelFork (artinSchreierHom S p hchar).hom :=
  (KernelFork.ofι (kernel.ι (artinSchreierHom S p hchar)) (kernel.condition _)).map
    (sheafToPresheaf (smallEtaleTopology S) AddCommGrpCat.{u})

private noncomputable def artinSchreierKernelForkIsLimit (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) : IsLimit (artinSchreierKernelFork S p hchar) :=
  KernelFork.mapIsLimit _ (kernelIsKernel (artinSchreierHom S p hchar)) _

private noncomputable def artinSchreierConstToKernel (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) :
    artinSchreierConstants S p ⟶ (kernel (artinSchreierHom S p hchar)).obj :=
  (artinSchreierKernelForkIsLimit S p hchar).lift
    (KernelFork.ofι _ (artinSchreierConstToGa_comp S p hchar))

private lemma artinSchreierConstToKernel_comp (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) :
    artinSchreierConstToKernel S p hchar ≫ (kernel.ι (artinSchreierHom S p hchar)).hom =
      artinSchreierConstToGa S p hchar :=
  (artinSchreierKernelForkIsLimit S p hchar).fac _ WalkingParallelPair.zero

private lemma artinSchreierConstToKernel_ι_app (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) (U : S.Etale) (c : ULift.{u} (ZMod p)) :
    (kernel.ι (artinSchreierHom S p hchar)).hom.app (op U)
      ((artinSchreierConstToKernel S p hchar).app (op U) c) =
        artinSchreierCast p (characteristic_of_appTop U.hom hchar) c.down :=
  DFunLike.congr_fun (congrArg (fun m ↦ (m.app (op U)).hom)
    (artinSchreierConstToKernel_comp S p hchar)) c

private lemma artinSchreierKernel_ι_injective (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) (U : S.Etale) :
    Function.Injective ((kernel.ι (artinSchreierHom S p hchar)).hom.app (op U)) := by
  let f := artinSchreierHom S p hchar
  have hmono : Mono (kernel.ι f).hom :=
    Functor.map_mono (sheafToPresheaf (smallEtaleTopology S) AddCommGrpCat.{u}) (kernel.ι f)
  exact (AddCommGrpCat.mono_iff_injective _).mp
    ((NatTrans.mono_iff_mono_app _).mp hmono (op U))

private instance artinSchreierConstToKernel_locallyInjective (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) :
    Presheaf.IsLocallyInjective (smallEtaleTopology S) (artinSchreierConstToKernel S p hchar) where
  equalizerSieve_mem {U} c d h := by
    by_cases he : c = d
    · subst d
      simp
    · have : IsEmpty U.unop.left := ⟨fun x ↦ he ?_⟩
      · exact (smallEtaleTopology S).superset_covering bot_le
          (bot_mem_smallGrothendieckTopology _)
      have H := congrArg ((kernel.ι (artinSchreierHom S p hchar)).hom.app U) h
      let g := (U.unop.left.presheaf.germ ⊤ x (by simp)).hom
      let f := artinSchreierCast p (characteristic_of_appTop U.unop.hom hchar)
      have H' : f c.down = f d.down :=
        (artinSchreierConstToKernel_ι_app S p hchar U.unop c).symm.trans <|
          H.trans (artinSchreierConstToKernel_ι_app S p hchar U.unop d)
      exact ULift.ext ((g.comp f).injective (congrArg g H'))

private lemma artinSchreierKernel_section_pow (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) (U : S.Etale)
    (t : (kernel (artinSchreierHom S p hchar)).obj.obj (op U)) :
    let a : Γ(U.left, ⊤) := (kernel.ι (artinSchreierHom S p hchar)).hom.app (op U) t
    a ^ p = a := by
  dsimp only
  apply sub_eq_zero.mp
  exact DFunLike.congr_fun (congrArg (fun m ↦ (m.hom.app (op U)).hom)
    (kernel.condition (artinSchreierHom S p hchar))) t

private instance artinSchreierConstToKernel_locallySurjective (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) :
    Presheaf.IsLocallySurjective (smallEtaleTopology S) (artinSchreierConstToKernel S p hchar) where
  imageSieve_mem {U} t := by
    let ι := (kernel.ι (artinSchreierHom S p hchar)).hom
    let a : Γ(U.left, ⊤) := ι.app (op U) t
    let hU := characteristic_of_appTop U.hom hchar
    choose V hV c hc using fun x ↦ exists_open_artinSchreier_const p hU a
      (artinSchreierKernel_section_pow S p hchar U t) x
    let f (x : U.left) : Etale.mk ((V x).ι ≫ U.hom) ⟶ U :=
      MorphismProperty.Over.homMk (V x).ι
    refine (smallEtaleTopology S).superset_covering ?_
      ((ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
      intro x
      refine ⟨ULift.up (c x), artinSchreierKernel_ι_injective S p hchar _ ?_⟩
      have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (ι.naturality (f x).op)) t
      exact (artinSchreierConstToKernel_ι_app S p hchar
        (Etale.mk ((V x).ι ≫ U.hom)) (ULift.up (c x))).trans ((hc x).symm.trans h.symm)
    · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, ⟨x, hV x⟩, rfl⟩

/-- The constant additive sheaf with value ℤ/pℤ on the small étale site. -/
noncomputable abbrev artinSchreierConstant (p : ℕ) :
    Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (constantSheaf (smallEtaleTopology S) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} (ZMod p)))

private noncomputable def artinSchreierConstantToKernel (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) :
    artinSchreierConstant S p ⟶ kernel (artinSchreierHom S p hchar) :=
  ⟨sheafifyLift _ (artinSchreierConstToKernel S p hchar)
    (kernel (artinSchreierHom S p hchar)).property⟩

private theorem artinSchreierConstantToKernel_isIso (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) : IsIso (artinSchreierConstantToKernel S p hchar) :=
  ((smallEtaleTopology S).W_sheafToPresheaf_map_iff_isIso _).1 <|
    (smallEtaleTopology S).W.of_precomp _ _ ((smallEtaleTopology S).W_toSheafify
      (artinSchreierConstants S p)) <| by
      change (smallEtaleTopology S).W (toSheafify (smallEtaleTopology S)
        (artinSchreierConstants S p) ≫ sheafifyLift (smallEtaleTopology S)
          (artinSchreierConstToKernel S p hchar) (kernel (artinSchreierHom S p hchar)).property)
      rw [toSheafify_sheafifyLift]
      exact (smallEtaleTopology S).W_of_isLocallyBijective (artinSchreierConstToKernel S p hchar)

/-- The constant sheaf of prime-field elements is the kernel of Frobenius minus identity. -/
noncomputable def artinSchreierConstantIsoKernel (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) :
    artinSchreierConstant S p ≅ kernel (artinSchreierHom S p hchar) :=
  @asIso _ _ _ _ _ (artinSchreierConstantToKernel_isIso S p hchar)

/-- The inclusion of the constant sheaf of prime-field elements into the additive group. -/
noncomputable def artinSchreierInclusion (p : ℕ) [Fact p.Prime] (hchar : (p : Γ(S, ⊤)) = 0) :
    artinSchreierConstant S p ⟶ GaEtale S :=
  (artinSchreierConstantIsoKernel S p hchar).hom ≫ kernel.ι (artinSchreierHom S p hchar)

/-- The inclusion sends the class of a section of the constant presheaf to the corresponding
prime-field element of the ring of sections. -/
lemma artinSchreierInclusion_app_toSheafify (p : ℕ) [Fact p.Prime]
    (hchar : (p : Γ(S, ⊤)) = 0) (U : S.Etale) (c : ULift.{u} (ZMod p)) :
    (artinSchreierInclusion S p hchar).hom.app (op U)
      ((toSheafify (smallEtaleTopology S)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} (ZMod p))))).app (op U) c) =
      (ZMod.cast c.down : Γ(U.left, ⊤)) := by
  have h : toSheafify (smallEtaleTopology S) (artinSchreierConstants S p) ≫
      (artinSchreierInclusion S p hchar).hom = artinSchreierConstToGa S p hchar := by
    change toSheafify (smallEtaleTopology S) (artinSchreierConstants S p) ≫
      sheafifyLift (smallEtaleTopology S) (artinSchreierConstToKernel S p hchar)
        (kernel (artinSchreierHom S p hchar)).property ≫
          (kernel.ι (artinSchreierHom S p hchar)).hom = _
    rw [← Category.assoc, toSheafify_sheafifyLift, artinSchreierConstToKernel_comp]
  exact DFunLike.congr_fun (congrArg (fun m ↦ (m.app (op U)).hom) h) c

/-- The complex formed by the inclusion of constants and the Artin–Schreier map. -/
noncomputable def artinSchreierComplex (p : ℕ) [Fact p.Prime] (hchar : (p : Γ(S, ⊤)) = 0) :
    ShortComplex (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}) :=
  ShortComplex.mk (artinSchreierInclusion S p hchar) (artinSchreierHom S p hchar) (by
    simp [artinSchreierInclusion])

/-- The Artin–Schreier sequence on the small étale site is short exact. -/
@[stacks 0A3J]
theorem artinSchreier_sequence (p : ℕ) [Fact p.Prime] (hchar : (p : Γ(S, ⊤)) = 0) :
    (artinSchreierComplex S p hchar).ShortExact := by
  let E := artinSchreierComplex S p hchar
  let e := artinSchreierConstantIsoKernel S p hchar
  have : Mono E.f := mono_comp e.hom (kernel.ι (artinSchreierHom S p hchar))
  have : Epi E.g := epi_artinSchreierHom S p hchar
  exact ⟨E.exact_of_f_is_kernel (IsKernel.isoKernel E.g E.f (kernelIsKernel E.g) e rfl)⟩

end AlgebraicGeometry.Scheme
