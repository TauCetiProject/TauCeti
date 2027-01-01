/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Retract
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.CategoryTheory.Retract.Biproduct

/-!
# Finite free covers of linearized Frobenius modules

A finite module with invertible Frobenius linearization admits an equivariant surjection from
one whose underlying module is finite free. The scalar endomorphism need not be invertible or flat.

An arbitrary free cover need not admit a lift with invertible linearization on the same carrier.
Instead, identify the scalar extension of the free module with itself via a basis, and lift both
the linearization and its inverse to maps `b` and `a` on the free module. On two copies of the free
module, use the isomorphism `(x,y) ↦ (b (x − a y) + y, x − a y)`. The correction `1 − b a` on the
second summand of the first component is killed by the projection to the original module.

If the module `M` is projective, it is an equivariant *retract* of one whose underlying module is
finite free (`TauCeti.FrobeniusModuleCat.exists_finite_free_retract`). For a retract `M` of a free
module `P`, both `P` and its scalar extension contain a copy of the scalar extension of `M`.
Exchanging these copies gives an isomorphism of `P ⊕ P` with its scalar extension that extends the
linearization of `M`.

If the target of a cover is projective, the underlying surjection splits. Extension of scalars
preserves this split kernel sequence, so the kernel inherits an invertible linearization. The
splitting is only a splitting of the underlying modules.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Lemma 1.5.2 and
  Corollary 1.5.3, with the correction in *Relative p-adic Hodge theory, II: Imperfect period
  rings*, Appendix A.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}

/-- Double a projective cover identified with its scalar extension to lift the linearization. -/
private theorem exists_biprod_linearization (M : FrobeniusModuleCat σ)
    {P : ModuleCat.{u} S} [Projective P] (q : P ⟶ M.carrier) [Epi q]
    (e : (ModuleCat.extendScalars σ).obj P ≅ P) :
    ∃ L : (ModuleCat.extendScalars σ).obj (P ⊞ P) ≅ P ⊞ P,
      (ModuleCat.extendScalars σ).map (biprod.desc q 0) ≫ M.linearization.hom =
        L.hom ≫ biprod.desc q 0 := by
  let F := ModuleCat.extendScalars σ
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars σ : ModuleCat.{u} S ⥤ _) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let a := Projective.factorThru (q ≫ M.linearization.inv) (F.map q) ≫ e.hom
  let b := Projective.factorThru (e.inv ≫ F.map q ≫ M.linearization.hom) q
  have hb : b ≫ q = e.inv ≫ F.map q ≫ M.linearization.hom := Projective.factorThru_comp _ _
  have hab : a ≫ b ≫ q = q := by simp [a, hb]
  let d : P ⊞ P ≅ P ⊞ P :=
    Biprod.unipotentLower (-a) ≪≫ biprod.braiding P P ≪≫ Biprod.unipotentLower b
  have hq (g : P ⟶ M.carrier) : biprod.desc g (0 : P ⟶ M.carrier) = biprod.fst ≫ g := by
    simp [biprod.desc_eq]
  have hd : d.hom ≫ biprod.desc q 0 = biprod.desc (b ≫ q) 0 := by
    rw [hq]
    apply biprod.hom_ext' <;>
      simp [d, biprod.braiding, reassoc_of% Biprod.ofComponents_fst,
        reassoc_of% Biprod.ofComponents_snd, Preadditive.comp_add, Preadditive.add_comp, hab]
  refine ⟨(F.mapBiprod P P ≪≫ biprod.mapIso e e) ≪≫ d, ?_⟩
  -- Both sides factor through the first projection of the scalar-extended biproduct.
  rw [Iso.trans_hom, Category.assoc, hd]
  simp [hq, hb, F]

/-- Let `M` be a retract of `P`, and let `F` be an additive endofunctor with `F P ≅ P`. Then an
isomorphism `F M ≅ M` extends to an isomorphism `F (P ⊞ P) ≅ P ⊞ P` that is compatible with the
inclusion and the projection of `M` in the first summand. -/
private theorem exists_biprod_iso_of_retract {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] (F : C ⥤ C) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
    {M P : C} (l : F.obj M ≅ M) (r : Retract M P) (e : F.obj P ≅ P) :
    ∃ L : F.obj (P ⊞ P) ≅ P ⊞ P,
      F.map (r.i ≫ biprod.inl) ≫ L.hom = l.hom ≫ r.i ≫ biprod.inl ∧
      F.map (biprod.fst ≫ r.r) ≫ l.hom = L.hom ≫ biprod.fst ≫ r.r := by
  let r' : Retract (F.obj M) P := l.retract.trans r
  -- `θ` exchanges the copies of `F.obj M` in `F.obj P` and in `P`.
  let θ : F.obj P ⊞ P ≅ F.obj P ⊞ P := Retract.biprodSwapIso (F := 𝟭 C) (r.map F) r'
  have hi : F.map r.i ≫ biprod.inl ≫ θ.hom = l.hom ≫ r.i ≫ biprod.inr := by
    simpa only [Functor.id_map, Functor.id_obj, Retract.map_i, Retract.trans_i, Iso.retract_i,
      Category.assoc, r'] using (r.map F).i_map_inl_map_biprodSwapIso_hom (F := 𝟭 C) r'
  have hr : θ.hom ≫ biprod.snd ≫ r.r = biprod.fst ≫ F.map r.r ≫ l.hom := by
    rw [← cancel_mono l.inv]
    simpa only [Functor.id_map, Functor.id_obj, Retract.map_r, Retract.trans_r, Iso.retract_r,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, r'] using
        (r.map F).map_biprodSwapIso_hom_map_snd_r (F := 𝟭 C) r'
  have hinl : F.map biprod.inl ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd) =
      (biprod.inl : F.obj P ⟶ F.obj P ⊞ F.obj P) := by
    rw [← F.mapBiprod_hom, ← Iso.eq_comp_inv, F.mapBiprod_inv, biprod.inl_desc]
  have hinr : biprod.inr ≫ biprod.lift biprod.snd biprod.fst = (biprod.inl : P ⟶ P ⊞ F.obj P) := by
    ext <;> simp
  refine ⟨F.mapBiprod P P ≪≫ biprod.mapIso (Iso.refl _) e ≪≫ θ ≪≫ biprod.braiding _ _ ≪≫
    biprod.mapIso (Iso.refl _) e, ?_, ?_⟩
  · simp [reassoc_of% hinl, reassoc_of% hi, reassoc_of% hinr]
  · simp [hr]

/-- A finite free coordinate module is isomorphic to its scalar extension along `σ`. -/
private noncomputable def extendScalarsPiIso (σ : S →+* S) (n : ℕ) :
    (ModuleCat.extendScalars σ).obj (ModuleCat.of S (Fin n → S)) ≅ ModuleCat.of S (Fin n → S) :=
  let F := ModuleCat.extendScalars σ
  let i : (⨁ fun _ : Fin n ↦ ModuleCat.of S S) ≅ ModuleCat.of S (Fin n → S) :=
    ModuleCat.biproductIsoPi _
  F.mapIso i.symm ≪≫ F.mapBiproduct _ ≪≫
    biproduct.mapIso (fun _ ↦ (tensorUnit σ).linearization) ≪≫ i

/-- Every finite linearized Frobenius module admits an equivariant surjection from a finite free
linearized Frobenius module. Surjectivity concerns the underlying module map. -/
theorem exists_finite_free_cover (M : FrobeniusModuleCat σ) [Module.Finite S M.carrier] :
    ∃ (P : FrobeniusModuleCat σ) (q : P ⟶ M),
      Module.Free S P.carrier ∧ Module.Finite S P.carrier ∧ Function.Surjective q.hom.f := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' S M.carrier
  let P := ModuleCat.of S (Fin n → S)
  let f : P ⟶ M.carrier := ModuleCat.ofHom q
  have : Epi f := (ModuleCat.epi_iff_surjective f).2 hq
  have : Projective P := ModuleCat.projective_of_free (Pi.basisFun S (Fin n))
  obtain ⟨L, hL⟩ := exists_biprod_linearization M f (extendScalarsPiIso σ n)
  let e := (ModuleCat.biprodIsoProd P P).toLinearEquiv
  let Q : FrobeniusModuleCat σ := ⟨P ⊞ P, L⟩
  have hsurj : Function.Surjective (biprod.desc f (0 : P ⟶ M.carrier)) := by
    apply (ModuleCat.epi_iff_surjective _).mp
    exact epi_of_epi_fac (biprod.inl_desc f 0)
  exact ⟨Q, homMk (biprod.desc f 0) hL, Module.Free.of_equiv e.symm,
    Module.Finite.equiv e.symm, by simpa only [homMk_hom_f] using hsurj⟩

/-- **Every finite projective linearized Frobenius module is a retract of a finite free one**, by
equivariant maps and for every scalar endomorphism. -/
theorem exists_finite_free_retract (M : FrobeniusModuleCat σ) [Module.Finite S M.carrier]
    [Module.Projective S M.carrier] :
    ∃ P : FrobeniusModuleCat σ,
      Module.Free S P.carrier ∧ Module.Finite S P.carrier ∧ Nonempty (Retract M P) := by
  obtain ⟨n, q, s, -, -, hqs⟩ := Module.Finite.exists_comp_eq_id_of_projective S M.carrier
  let P := ModuleCat.of S (Fin n → S)
  let r : Retract M.carrier P := ⟨ModuleCat.ofHom s, ModuleCat.ofHom q, ModuleCat.hom_ext hqs⟩
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars σ) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  obtain ⟨L, hi, hr⟩ := exists_biprod_iso_of_retract (ModuleCat.extendScalars σ) M.linearization r
    (extendScalarsPiIso σ n)
  let e := (ModuleCat.biprodIsoProd P P).toLinearEquiv
  let Q : FrobeniusModuleCat σ := ⟨P ⊞ P, L⟩
  let R : Retract M Q :=
    { i := homMk (r.i ≫ biprod.inl) hi
      r := homMk (biprod.fst ≫ r.r) hr
      retract := hom_ext (by simp) }
  exact ⟨Q, Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ⟨R⟩⟩

/-- The kernel of an equivariant surjection of finite projective linearized Frobenius modules
inherits an invertible linearization and is finite projective. The resulting sequence splits
on underlying modules. -/
theorem exists_finite_projective_kernel_of_surjective {P M : FrobeniusModuleCat σ}
    [Module.Finite S P.carrier] [Module.Projective S P.carrier] [Module.Projective S M.carrier]
    (q : P ⟶ M) (hq : Function.Surjective q.hom.f) :
    ∃ (N : FrobeniusModuleCat σ) (i : N ⟶ P) (w : i.hom.f ≫ q.hom.f = 0),
      Module.Finite S N.carrier ∧ Module.Projective S N.carrier ∧
        Nonempty (ShortComplex.mk i.hom.f q.hom.f w).Splitting := by
  let f := q.hom.f
  let T := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hg : Epi f := (ModuleCat.epi_iff_surjective f).2 hq
  have : Epi T.g := hg
  have : Projective T.X₃ := (inferInstance : Projective M.carrier)
  have hT : T.ShortExact := ⟨ShortComplex.kernelSequence_exact f⟩
  let s := hT.splittingOfProjective
  let F := ModuleCat.extendScalars σ
  -- Tensoring preserves this splitting, even if the endomorphism is not flat.
  let h := (s.map F).fIsKernel
  let e := h.conePointUniqueUpToIso (kernelIsKernel (F.map f))
  let k := kernel.mapIso (F.map f) f P.linearization M.linearization
    (map_hom_f_comp_linearization_hom q)
  let N : FrobeniusModuleCat σ := ⟨kernel f, e ≪≫ k⟩
  have hi : (e ≪≫ k).hom ≫ kernel.ι f = F.map (kernel.ι f) ≫ P.linearization.hom := by
    simpa [k, e, T, Category.assoc] using congrArg (· ≫ P.linearization.hom)
      (h.conePointUniqueUpToIso_hom_comp (kernelIsKernel (F.map f)) WalkingParallelPair.zero)
  let i : N ⟶ P := homMk (kernel.ι f) hi.symm
  have hi' : i.hom.f = kernel.ι f := homMk_hom_f _ _
  have hr : Function.Surjective s.r.hom := by
    have : IsSplitEpi s.r := ⟨⟨T.f, s.f_r⟩⟩
    exact (ModuleCat.epi_iff_surjective s.r).1 inferInstance
  have : Module.Finite S T.X₂ := (inferInstance : Module.Finite S P.carrier)
  have : Module.Projective S T.X₂ := (inferInstance : Module.Projective S P.carrier)
  refine ⟨N, i, by simp [hi', f], Module.Finite.of_surjective s.r.hom hr, ?_, ?_⟩
  · exact Module.Projective.of_split T.f.hom s.r.hom (congrArg ModuleCat.Hom.hom s.f_r)
  · simpa only [hi'] using (⟨s⟩ : Nonempty T.Splitting)

end TauCeti.FrobeniusModuleCat
