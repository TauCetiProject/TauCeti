/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.Commutator.Basic

/-!
# Coinvariants of a homomorphism's kernel

For a group homomorphism `q : E →* G` with kernel `N`, the abelian group `N / [E, N]`
is the group of coinvariants of `Nᵃᵇ` under conjugation by `E`. It embeds into
`E / [E, N]` as a central subgroup and is functorial in commuting squares.
If `N` is central in `E`, the coinvariants identify canonically with `N`.
-/

public section

open Function Subgroup
open scoped commutatorElement

namespace MonoidHom

variable {E G : Type*} [Group E] [Group G]

/-- The coinvariants of the abelianization of the kernel, namely `ker q / [E, ker q]`. -/
def KerCoinvariants (q : E →* G) :=
  q.ker ⧸ (⁅(⊤ : Subgroup E), q.ker⁆).subgroupOf q.ker
  deriving Group

namespace KerCoinvariants

variable (q : E →* G)

/-- The quotient map from the kernel to its coinvariants. -/
def mk : q.ker →* q.KerCoinvariants := QuotientGroup.mk' _

/-- Every coinvariant class has a representative in the kernel. -/
theorem mk_surjective : Surjective (mk q) := QuotientGroup.mk'_surjective _

/-- A kernel element represents the identity exactly when it lies in the relative commutator. -/
@[simp]
theorem mk_eq_one_iff (x : q.ker) :
    mk q x = 1 ↔ (x : E) ∈ ⁅(⊤ : Subgroup E), q.ker⁆ := by
  rw [← MonoidHom.mem_ker]
  have hker : (mk q).ker = (⁅(⊤ : Subgroup E), q.ker⁆).subgroupOf q.ker :=
    QuotientGroup.ker_mk' _
  rw [hker, mem_subgroupOf]

/-- View the coinvariant kernel as a subgroup of the quotient of the total group. -/
def toQuotient : q.KerCoinvariants →* (E ⧸ ⁅(⊤ : Subgroup E), q.ker⁆) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp q.ker.subtype) <| by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact le_rfl

/-- The embedding sends a kernel class to the class of its representative in the total quotient. -/
@[simp]
theorem toQuotient_mk (x : q.ker) :
    toQuotient q (mk q x) = QuotientGroup.mk' _ (x : E) := (rfl)

/-- The coinvariant kernel embeds into the total quotient. -/
theorem toQuotient_injective : Injective (toQuotient q) := by
  rw [← ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨y, rfl⟩ := mk_surjective q x
  rw [mem_ker, toQuotient_mk, ← mem_ker, QuotientGroup.ker_mk'] at hx
  exact (mk_eq_one_iff q y).2 hx

/-- The image of a kernel element commutes with every class from the total group. -/
theorem commute_mk_toQuotient (x : E) (y : q.ker) :
    Commute (QuotientGroup.mk' ⁅(⊤ : Subgroup E), q.ker⁆ x)
      (toQuotient q (mk q y)) := by
  rw [toQuotient_mk]
  exact QuotientGroup.commute_mk_iff.mpr (commutator_mem_commutator (mem_top x) y.property)

instance : CommGroup q.KerCoinvariants where
  mul_comm x y := by
    obtain ⟨x, rfl⟩ := mk_surjective q x
    obtain ⟨y, rfl⟩ := mk_surjective q y
    exact toQuotient_injective q (by simpa only [map_mul, toQuotient_mk] using
      (commute_mk_toQuotient q (x : E) y).eq)

/-- If the kernel is central, its coinvariants canonically identify with the kernel itself. -/
def equivKerOfLeCenter (h : q.ker ≤ center E) : q.KerCoinvariants ≃* q.ker :=
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [commutator_top_left_eq_bot_iff_le_center.mpr h, bot_subgroupOf])).trans
      (QuotientGroup.quotientBot)

/-- For a central kernel, the identification sends a class to its representative. -/
@[simp]
theorem equivKerOfLeCenter_mk (h : q.ker ≤ center E) (x : q.ker) :
    equivKerOfLeCenter q h (mk q x) = x := (rfl)

section Map

variable {E' G' : Type*} [Group E'] [Group G']

/-- A commuting square of group homomorphisms induces a map of kernel coinvariants. -/
def map {q : E →* G} {q' : E' →* G'} (f : E →* E') (g : G →* G')
    (h : q'.comp f = g.comp q) : q.KerCoinvariants →* q'.KerCoinvariants :=
  QuotientGroup.map _ _ ((f.comp q.ker.subtype).codRestrict q'.ker fun x ↦ by
    simpa [mem_ker.mp x.property] using DFunLike.congr_fun h (x : E)) <| by
      intro x hx
      have hker : q.ker.map f ≤ q'.ker := by
        rintro _ ⟨a, ha, rfl⟩
        simpa [mem_ker.mp ha] using DFunLike.congr_fun h a
      have hcomm : (⁅(⊤ : Subgroup E), q.ker⁆).map f ≤ ⁅(⊤ : Subgroup E'), q'.ker⁆ := by
        rw [Subgroup.map_commutator]
        exact commutator_mono le_top hker
      exact hcomm (mem_map_of_mem f (mem_subgroupOf.mp hx))

/-- The induced map on coinvariants sends the class of a kernel element to the class of its
image under the homomorphism on total groups. -/
@[simp]
theorem map_mk {q : E →* G} {q' : E' →* G'} (f : E →* E') (g : G →* G')
    (h : q'.comp f = g.comp q) (x : q.ker) :
    map f g h (mk q x) = mk q' ⟨f x, by
      simpa [mem_ker.mp x.property] using DFunLike.congr_fun h (x : E)⟩ := (rfl)

end Map

end KerCoinvariants
end MonoidHom
